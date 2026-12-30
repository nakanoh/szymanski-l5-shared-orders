module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Nat.Find

@[expose] public section
open scoped Classical
noncomputable section
namespace SharedAffine

abbrev Bit := ZMod 2
abbrev X (n : ℕ) := Fin n → Bit
abbrev Mat (n : ℕ) := X n →ₗ[Bit] X n
variable {n : ℕ} (A : Mat n) (b : X n)

def dst (x : X n) := A x + b
def Flip (i : Fin n) (x : X n) : Prop := dst A b x i ≠ x i
def Active (i : Fin n) : Prop := ∃ x, Flip A b i x

/-- The tail of the dart uses the target before i and the source from i on. -/
def Share (i : Fin n) (x y : X n) : Prop :=
  Flip A b i x ∧ Flip A b i y ∧
    (∀ j, i ≤ j → y j = x j) ∧
    (∀ j, j < i → dst A b y j = dst A b x j)

def fibre (i : Fin n) (x : X n) : Finset (X n) :=
  Finset.univ.filter (fun y => Share A b i x y)

def LoadOK (d : ℕ) : Prop := 0 < d ∧ ∀ i x, (fibre A b i x).card ≤ d
def ColorOK (d : ℕ) : Prop :=
  ∃ f : X n → Fin d, ∀ i x y, Share A b i x y → f x = f y → x = y

def V (i : Fin n) : Submodule Bit (X n) where
  carrier := {v | (∀ j, i ≤ j → v j = 0) ∧ (∀ j, j ≤ i → A v j = 0)}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    constructor
    · intro j hj
      rw [Pi.add_apply, hu.1 j hj, hv.1 j hj, add_zero]
    · intro j hj
      rw [map_add, Pi.add_apply, hu.2 j hj, hv.2 j hj, add_zero]
  smul_mem' := by
    intro r v hv
    constructor
    · intro j hj
      rw [Pi.smul_apply, hv.1 j hj, smul_zero]
    · intro j hj
      rw [map_smul, Pi.smul_apply, hv.2 j hj, smul_zero]

theorem bit_unique : ∀ u v w : Bit, u ≠ w → v ≠ w → u = v := by decide
theorem bit_one : ∀ u : Bit, u ≠ 0 → u = 1 := by decide

theorem out_eq (x y : X n) (j : Fin n) :
    A (y - x) j = 0 ↔ dst A b y j = dst A b x j := by
  rw [map_sub, Pi.sub_apply, sub_eq_zero]
  change (A y j = A x j) ↔ (A y j + b j = A x j + b j)
  exact ⟨fun e => congrArg (fun z => z + b j) e, fun e => add_right_cancel e⟩

theorem share_iff (i : Fin n) (x y : X n) :
    Share A b i x y ↔ Flip A b i x ∧ y - x ∈ V A i := by
  constructor
  · rintro ⟨hx, hy, hs, ht⟩
    refine ⟨hx, ?_, ?_⟩
    · intro j hj
      rw [Pi.sub_apply, sub_eq_zero]
      exact hs j hj
    · intro j hj
      apply (out_eq A b x y j).mpr
      rcases lt_or_eq_of_le hj with h | e
      · exact ht j h
      · subst j
        exact bit_unique _ _ (x i) (fun he => hy (he.trans (hs i le_rfl).symm)) hx
  · rintro ⟨hx, hv⟩
    have hs : ∀ j, i ≤ j → y j = x j := by
      intro j hj
      have hh := hv.1 j hj
      rw [Pi.sub_apply, sub_eq_zero] at hh
      exact hh
    have ht : ∀ j, j ≤ i → dst A b y j = dst A b x j :=
      fun j hj => (out_eq A b x y j).mp (hv.2 j hj)
    exact ⟨hx, fun h => hx ((ht i le_rfl).symm.trans (h.trans (hs i le_rfl))),
      hs, fun j hj => ht j hj.le⟩

theorem fibre_count (i : Fin n) (x : X n) (hx : Flip A b i x) :
    (fibre A b i x).card = Fintype.card (V A i) := by
  let g : V A i → X n := fun v => v.val + x
  have inj : Function.Injective g := by
    intro u v e
    exact Subtype.ext (add_right_cancel (show u.val + x = v.val + x from e))
  have he : fibre A b i x = Finset.univ.image g := by
    ext y
    constructor
    · intro hy
      have h := ((share_iff A b i x y).mp (Finset.mem_filter.mp hy).2).2
      exact Finset.mem_image.mpr ⟨⟨y - x, h⟩, Finset.mem_univ _, sub_add_cancel y x⟩
    · intro hy
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply (share_iff A b i x (g v)).mpr
      refine ⟨hx, ?_⟩
      change v.val + x - x ∈ V A i
      rw [add_sub_cancel_right]
      exact v.property
  rw [he, Finset.card_image_of_injective _ inj, Finset.card_univ]

theorem avoid {U W : Type} [Zero U] [AddCommGroup W] [Fintype U] [Fintype W]
    (hcard : Fintype.card U ≤ Fintype.card W) (f : U → W) :
    ∃ c : W, ∀ v : U, v ≠ 0 → f v + c ≠ 0 := by
  by_contra nh
  let s := Finset.univ.erase (0 : U)
  have sub : (Finset.univ : Finset W) ⊆ s.image (fun x => -f x) := by
    intro y _
    have hex : ∃ x, x ≠ 0 ∧ f x + y = 0 := by
      by_contra h
      exact nh ⟨y, fun x hx he => h ⟨x, hx, he⟩⟩
    obtain ⟨x, hx, he⟩ := hex
    refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, ?_⟩
    calc
      -f x = -f x + (f x + y) := by rw [he, add_zero]
      _ = y := by rw [← add_assoc, neg_add_cancel, zero_add]
  have le : Fintype.card W ≤ s.card :=
    (Finset.card_le_card sub).trans Finset.card_image_le
  exact (not_lt_of_ge (hcard.trans le)) (Finset.card_erase_lt_of_mem (Finset.mem_univ _))

/-- At step m the first later active stage contains every conflicting difference
whose last nonzero input coordinate is m. One new column separates them all. -/
theorem separate (W : Type) [AddCommGroup W] [Module Bit W] [Fintype W]
    (bound : ∀ i, Active A b i → Fintype.card (V A i) ≤ Fintype.card W)
    (m : ℕ) (hm : m ≤ n) :
    ∃ L : X n →ₗ[Bit] W, ∀ i, Active A b i → ∀ v : X n, v ∈ V A i → v ≠ 0 →
      (∀ k : Fin n, m ≤ k.val → v k = 0) → L v ≠ 0 := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    intro i hi v hv hn ht
    exact False.elim (hn (funext fun k => ht k (Nat.zero_le _)))
  | succ m ih =>
    obtain ⟨L, hL⟩ := ih (Nat.le_of_succ_le hm)
    let j : Fin n := ⟨m, hm⟩
    let s := Finset.univ.filter (fun a : Fin n => j < a ∧ Active A b a)
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha', hmin⟩ := Finset.exists_min_image s id hs
      have ha : j < a ∧ Active A b a := (Finset.mem_filter.mp ha').2
      obtain ⟨c, hc⟩ := avoid (bound a ha.2) (fun v : V A a => L v.val)
      let T : X n →ₗ[Bit] W := {
        toFun := fun v => v j • c
        map_add' := by
          intro u v
          change (u j + v j) • c = u j • c + v j • c
          exact add_smul _ _ _
        map_smul' := by
          intro r v
          change (r * v j) • c = r • (v j • c)
          exact mul_smul _ _ _
      }
      refine ⟨L + T, ?_⟩
      intro i hi v hv hn ht
      change L v + v j • c ≠ 0
      by_cases hz : v j = 0
      · rw [hz, zero_smul, add_zero]
        apply hL i hi v hv hn
        intro k hk
        rcases eq_or_lt_of_le hk with e | h
        · have he : k = j := Fin.ext e.symm
          rw [he]
          exact hz
        · exact ht k h
      · have hji : j < i := lt_of_not_ge (fun h => hz (hv.1 j h))
        have hai : a ≤ i := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hi⟩)
        have hv' : v ∈ V A a := by
          constructor
          · intro k hk
            exact ht k (show j < k from lt_of_lt_of_le ha.1 hk)
          · intro k hk
            exact hv.2 k (hk.trans hai)
        rw [bit_one _ hz, one_smul]
        exact hc ⟨v, hv'⟩ (fun e => hn (congrArg Subtype.val e))
    · refine ⟨L, ?_⟩
      intro i hi v hv hn ht
      have hij : i ≤ j := le_of_not_gt (fun h =>
        hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hi⟩⟩)
      exact hL i hi v hv hn (fun k hk => hv.1 k (hij.trans (show j ≤ k from hk)))

theorem load_to_color {d : ℕ} (hd : LoadOK A b d) : ColorOK A b d := by
  let s := Finset.univ.filter (Active A b)
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hmax⟩ :=
      Finset.exists_max_image s (fun i => Fintype.card (V A i)) hs
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp ha).2
    have hcard : Fintype.card (V A a) ≤ d := by
      rw [← fibre_count A b a x hx]
      exact hd.2 a x
    have bound : ∀ i, Active A b i → Fintype.card (V A i) ≤ Fintype.card (V A a) :=
      fun i hi => hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    obtain ⟨L, hL⟩ := separate A b (V A a) bound n le_rfl
    let e := Fintype.equivFin (V A a)
    let f : X n → Fin d :=
      fun u => ⟨(e (L u)).val, lt_of_lt_of_le (e (L u)).isLt hcard⟩
    refine ⟨f, ?_⟩
    intro i u v huv he
    have he' : e (L u) = e (L v) := Fin.ext (congrArg (@Fin.val d) he)
    have eq := e.injective he'
    obtain ⟨hu, hv⟩ := (share_iff A b i u v).mp huv
    by_contra hne
    have nz : v - u ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
    apply hL i ⟨u, hu⟩ (v - u) hv nz
      (fun k hk => False.elim (Nat.not_le_of_lt k.isLt hk))
    rw [map_sub, eq, sub_self]
  · refine ⟨fun _ => ⟨0, hd.1⟩, ?_⟩
    intro i u v huv _
    exact False.elim (hs ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨u, huv.1⟩⟩⟩)

theorem color_to_load {d : ℕ} (hd : ColorOK A b d) : LoadOK A b d := by
  obtain ⟨f, hf⟩ := hd
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) (f 0).isLt, ?_⟩
  intro i x
  let s := fibre A b i x
  have inj : Function.Injective (fun y : ↥s => f y.val) := by
    intro y z he
    have hy : Share A b i x y.val := (Finset.mem_filter.mp y.property).2
    have hz : Share A b i x z.val := (Finset.mem_filter.mp z.property).2
    apply Subtype.ext
    apply hf i y.val z.val _ he
    exact ⟨hy.2.1, hz.2.1,
      fun j hj => (hz.2.2.1 j hj).trans (hy.2.2.1 j hj).symm,
      fun j hj => (hz.2.2.2 j hj).trans (hy.2.2.2 j hj).symm⟩
  have hb := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe, Fintype.card_fin] at hb
  exact hb

theorem fixed_order (d : ℕ) : LoadOK A b d ↔ ColorOK A b d :=
  ⟨load_to_color A b, color_to_load A b⟩

def reindex (σ : Equiv.Perm (Fin n)) : Mat n where
  toFun := fun x j => x (σ j)
  map_add' := by intro x y; rfl
  map_smul' := by intro r x; rfl

def ordered (σ : Equiv.Perm (Fin n)) : Mat n :=
  (reindex σ).comp (A.comp (reindex σ.symm))

variable {ι : Type*} (M : ι → Mat n) (t : ι → X n)

def feasible (test : Mat n → X n → ℕ → Prop) (k d : ℕ) : Prop :=
  ∃ orders : Fin k → Equiv.Perm (Fin n), ∀ l : ι, ∃ a : Fin k,
    test (ordered (M l) (orders a)) (reindex (orders a) (t l)) d

theorem shared_iff (k d : ℕ) :
    feasible M t LoadOK k d ↔ feasible M t ColorOK k d := by
  have he : @LoadOK n = @ColorOK n := by
    funext A' b' d'
    exact propext (fixed_order A' b' d')
  rw [he]

variable {k : ℕ}
theorem hasLoad (hk : 0 < k) : ∃ d, feasible M t LoadOK k d := by
  refine ⟨Fintype.card (X n), fun _ => Equiv.refl _, ?_⟩
  intro l
  exact ⟨⟨0, hk⟩, Fintype.card_pos, fun _ _ => Finset.card_le_univ _⟩

theorem hasColor (hk : 0 < k) : ∃ d, feasible M t ColorOK k d := by
  obtain ⟨d, hd⟩ := hasLoad M t hk
  exact ⟨d, (shared_iff M t k d).mp hd⟩

def C (hk : 0 < k) := Nat.find (hasLoad M t hk)
def P (hk : 0 < k) := Nat.find (hasColor M t hk)

theorem parallel_eq_congestion (hk : 0 < k) : P M t hk = C M t hk := by
  apply Nat.le_antisymm
  · exact Nat.find_min' (hasColor M t hk)
      ((shared_iff M t k _).mp (Nat.find_spec (hasLoad M t hk)))
  · exact Nat.find_min' (hasLoad M t hk)
      ((shared_iff M t k _).mpr (Nat.find_spec (hasColor M t hk)))

structure Matching (m : ℕ) where
  mate : Equiv.Perm (Fin m)
  invol : Function.Involutive mate
  moves : ∀ i, mate i ≠ i

def swaps (F : ι → Matching n) (l : ι) : Mat n := reindex (F l).mate

theorem matching_family (F : ι → Matching n) (hk : 0 < k) :
    P (swaps F) (fun _ => 0) hk = C (swaps F) (fun _ => 0) hk :=
  parallel_eq_congestion _ _ hk

end SharedAffine
