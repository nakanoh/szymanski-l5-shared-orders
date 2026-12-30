module

public import Affine

@[expose] public section
open scoped Classical
noncomputable section
namespace SharedAffine
namespace Matching
variable {n : ℕ} (F : Matching n)

/-- At stage i, pairs counted here straddle i without touching it. -/
def inside (i : Fin n) := Finset.univ.filter (fun j => j < i ∧ i < F.mate j)
def before (i : Fin n) := Finset.univ.filter (fun j => j < i ∧ i ≤ F.mate j)
def afterCut (i : Fin n) := Finset.univ.filter (fun j => j ≤ i ∧ i < F.mate j)

def WidthLE (w : ℕ) : Prop :=
  ∀ i, (F.before i).card ≤ w ∧ (F.afterCut i).card ≤ w

theorem local_cut (i : Fin n) :
    max (F.before i).card (F.afterCut i).card = (F.inside i).card + 1 := by
  rcases lt_or_gt_of_ne (F.moves i) with h|h
  · have e : F.before i = insert (F.mate i) (F.inside i) := by
      ext j
      simp only [before,inside,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      have he : F.mate j = i ↔ j = F.mate i :=
        ⟨fun g => by rw [← g, F.invol], fun g => by rw [g,F.invol]⟩
      omega
    have f : F.afterCut i = F.inside i := by
      ext j
      simp only [afterCut,inside,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases e' : j = i
      · subst j
        omega
      · omega
    have g : F.mate i ∉ F.inside i := by simp [inside,F.invol i]
    rw [e, f, Finset.card_insert_of_notMem g]
    omega
  · have e : F.afterCut i = insert i (F.inside i) := by
      ext j
      simp only [afterCut,inside,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      by_cases e' : j = i
      · subst j
        omega
      · omega
    have f : F.before i = F.inside i := by
      ext j
      simp only [before,inside,Finset.mem_filter,Finset.mem_univ,true_and]
      have he : F.mate j = i → j = F.mate i := fun g => by rw [← g,F.invol]
      omega
    have g : i ∉ F.inside i := by simp [inside]
    rw [e, f, Finset.card_insert_of_notMem g]
    omega

theorem support (i : Fin n) (v : X n) :
    v ∈ V (reindex F.mate) i ↔ ∀ j, j ∉ F.inside i → v j = 0 := by
  constructor
  · intro hv j hj
    simp only [inside, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases a : i ≤ j
    · exact hv.1 _ a
    · have t := hv.2 (F.mate j) (by omega)
      change v (F.mate (F.mate j)) = 0 at t
      rwa [F.invol] at t
  · intro hv
    constructor
    · intro j h
      apply hv
      simp [inside,not_lt_of_ge h]
    · intro j h
      change v (F.mate j) = 0
      apply hv
      simp [inside,F.invol j,not_lt_of_ge h]

def coordinates (i : Fin n) : V (reindex F.mate) i ≃ (↥(F.inside i) → Bit) where
  toFun v j := v.val j.val
  invFun f := ⟨fun j => if h : j ∈ F.inside i then f ⟨j,h⟩ else 0, by
    apply (F.support i _).mpr
    intro j hj
    simp [hj]⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    by_cases h : j ∈ F.inside i
    · simp [h]
    · simp [h,(F.support i v.val).mp v.property j h]
  right_inv f := by
    funext j
    simp [j.property]

theorem count (i : Fin n) :
    Fintype.card (V (reindex F.mate) i) = 2 ^ (F.inside i).card := by
  rw [Fintype.card_congr (F.coordinates i), Fintype.card_fun, Fintype.card_coe]
  rw [show Fintype.card Bit = 2 from ZMod.card 2]

theorem active (i : Fin n) : Active (reindex F.mate) 0 i := by
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp [Flip,dst,reindex,F.moves i]

theorem width_load (w : ℕ) : LoadOK (reindex F.mate) 0 (2^w) ↔ F.WidthLE (w+1) := by
  constructor
  · intro hd i
    obtain ⟨x,hx⟩ := F.active i
    have h := hd.2 i x
    rw [fibre_count _ _ _ _ hx, F.count, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
    have he := F.local_cut i
    omega
  · intro h
    refine ⟨Nat.pow_pos (by decide), ?_⟩
    intro i x
    by_cases hx : Flip (reindex F.mate) 0 i x
    · rw [fibre_count _ _ _ _ hx, F.count]
      apply Nat.pow_le_pow_right (by decide)
      have he := F.local_cut i
      have h' := h i
      omega
    · have hempty : fibre (reindex F.mate) 0 i x = ∅ := by
        ext y
        simp [fibre, Share, hx]
      rw [hempty,Finset.card_empty]
      exact Nat.zero_le _

def relabel (σ : Equiv.Perm (Fin n)) : Matching n where
  mate := (σ.trans F.mate).trans σ.symm
  invol j := by simp [F.invol (σ j)]
  moves j := by
    intro h
    apply F.moves (σ j)
    simpa using congrArg σ h

end Matching

def widths {ι : Type*} {n : ℕ} (F : ι → Matching n) (k w : ℕ) : Prop :=
  ∃ orders : Fin k → Equiv.Perm (Fin n), ∀ l : ι, ∃ a : Fin k,
    ((F l).relabel (orders a)).WidthLE w

theorem shared_width {ι : Type*} {n : ℕ} (F : ι → Matching n) (k w : ℕ) :
    feasible (swaps F) (fun _ => 0) LoadOK k (2^w) ↔ widths F k (w+1) := by
  unfold feasible widths
  apply exists_congr
  intro orders
  apply forall_congr'
  intro l
  apply exists_congr
  intro a
  rw [map_zero]
  exact ((F l).relabel (orders a)).width_load w

end SharedAffine

namespace SharedAffine
open scoped Classical
noncomputable section
variable {ι : Type*} {n k : ℕ} (F : ι → Matching n)

theorem width_exists (hk : 0 < k) : ∃ w, widths F k (w+1) := by
  refine ⟨n, fun _ => Equiv.refl _, ?_⟩
  intro l
  refine ⟨⟨0,hk⟩, ?_⟩
  intro i
  constructor <;> apply le_trans (Finset.card_le_univ _) <;> simp

/-- The least positive width. For a nonempty collection of nonempty matchings
this agrees with the usual cutwidth optimum. -/
def W (hk : 0 < k) := Nat.find (width_exists F hk) + 1

theorem least_width (hk : 0 < k) :
    IsLeast {w : ℕ | 0 < w ∧ widths F k w} (W F hk) := by
  refine ⟨⟨Nat.succ_pos _, Nat.find_spec (width_exists F hk)⟩, ?_⟩
  rintro (_ | w) ⟨hw, h⟩
  · omega
  · exact Nat.succ_le_succ (Nat.find_min' (width_exists F hk) h)

theorem exact_load [Nonempty ι] (hk : 0 < k) :
    C (swaps F) (fun _ => 0) hk = 2^(W F hk - 1) := by
  let t : ι → X n := fun _ => 0
  let d := C (swaps F) t hk
  let w := Nat.find (width_exists F hk)
  change d = 2^w
  have optimum : feasible (swaps F) t LoadOK k d :=
    Nat.find_spec (hasLoad (swaps F) t hk)
  apply Nat.le_antisymm
  · exact Nat.find_min' (hasLoad (swaps F) t hk)
      ((shared_width F k w).mpr (Nat.find_spec (width_exists F hk)))
  · obtain ⟨orders, ho⟩ := optimum
    have hd : 0 < d := by
      obtain ⟨l⟩ := ‹Nonempty ι›
      obtain ⟨a,ha⟩ := ho l
      exact ha.1
    suffices aux : ∀ m, w = m → 2^m ≤ d from aux w rfl
    intro m hm
    cases m with
    | zero => exact hd
    | succ m =>
      by_contra h
      have hd' : d < 2^(m+1) := lt_of_not_ge h
      have hw : widths F k (m+1) := by
        apply (shared_width F k m).mp
        refine ⟨orders, ?_⟩
        intro l
        obtain ⟨a,ha⟩ := ho l
        refine ⟨a, ?_⟩
        let R := (F l).relabel (orders a)
        change LoadOK (reindex R.mate) 0 d at ha
        change LoadOK (reindex R.mate) 0 (2^m)
        refine ⟨Nat.pow_pos (by decide), ?_⟩
        intro i x
        by_cases hx : Flip (reindex R.mate) 0 i x
        · have hx' := ha.2 i x
          rw [fibre_count _ _ _ _ hx,R.count] at hx' ⊢
          apply Nat.pow_le_pow_right (by decide)
          by_contra large
          exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show m+1 ≤ (R.inside i).card by omega))) (lt_of_le_of_lt hx' hd')
        · have hempty : fibre (reindex R.mate) 0 i x = ∅ := by
            ext y
            simp [fibre,Share,hx]
          rw [hempty,Finset.card_empty]
          exact Nat.zero_le _
      have hmin : w ≤ m := Nat.find_min' (width_exists F hk) hw
      omega

end
end SharedAffine

namespace SharedAffine
open scoped Classical
noncomputable section

variable {ι : Type*} {n k : ℕ} (F : ι → Matching n)

theorem widths_mono {u v : ℕ} (hu : widths F k u) (h : u ≤ v) : widths F k v := by
  obtain ⟨orders,ho⟩ := hu
  refine ⟨orders, ?_⟩
  intro l
  obtain ⟨a,ha⟩ := ho l
  exact ⟨a, fun i => ⟨(ha i).1.trans h, (ha i).2.trans h⟩⟩

/-- Direct finite threshold count. The feasibility predicate quantifies over
orders themselves. No generating function is used here. -/
theorem threshold_count (hk : 0 < k) (r : ℕ) :
    r - W F hk =
      ((Finset.range (r-1)).filter (fun d => widths F k (r-d-1))).card := by
  have hw := least_width F hk
  have hp : 0 < W F hk := hw.1.1
  have e : (Finset.range (r-1)).filter (fun d => widths F k (r-d-1)) =
      Finset.range (r-W F hk) := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hd,h⟩
      have hi := hw.2 (show (r-d-1) ∈ {w : ℕ | 0 < w ∧ widths F k w} from
        ⟨by omega,h⟩)
      omega
    · intro hd
      exact ⟨by omega,widths_mono F hw.1.2 (by omega)⟩
  rw [e,Finset.card_range]

end
end SharedAffine
