module
public import Arithmetic
public import Width
public import Separation

@[expose] public section
namespace Szymanski.Verified
open SharedAffine SharedOrders
open scoped Classical

theorem fixed_order {n : ℕ} (A : Mat n) (b : X n) (d : ℕ) :
    LoadOK A b d ↔ ColorOK A b d := by
  exact SharedAffine.fixed_order A b d

theorem parallel_eq_congestion {ι : Type*} {n k : ℕ} (M : ι → Mat n) (t : ι → X n) (hk : 0 < k) :
    P M t hk = C M t hk := by
  exact SharedAffine.parallel_eq_congestion M t hk

theorem matching_family {ι : Type*} {n k : ℕ} (F : ι → Matching n) (hk : 0 < k) :
    P (swaps F) (fun _ => 0) hk = C (swaps F) (fun _ => 0) hk := by
  exact SharedAffine.matching_family F hk

theorem shared_width {ι : Type*} {n : ℕ} (F : ι → Matching n) (k w : ℕ) :
    feasible (swaps F) (fun _ => 0) LoadOK k (2^w) ↔ widths F k (w+1) := by
  exact SharedAffine.shared_width F k w

theorem exact_load {ι : Type*} [Nonempty ι] {n k : ℕ} (F : ι → Matching n) (hk : 0 < k) :
    C (swaps F) (fun _ => 0) hk = 2^(W F hk - 1) := by
  exact SharedAffine.exact_load F hk

theorem threshold_count {ι : Type*} {n k : ℕ} (F : ι → Matching n) (hk : 0 < k) (r : ℕ) :
    r - W F hk = ((Finset.range (r-1)).filter (fun d => widths F k (r-d-1))).card := by
  exact SharedAffine.threshold_count F hk r

theorem involutive : Function.Involutive Separation.dest := by
  exact Separation.dest_inv

theorem separation (k : ℕ) (menu : Fin (k+1) → Separation.Rank) :
    IsLeast {n : ℕ | ∃ j, Separation.LoadLE (menu j) n} 2 ∧
    IsLeast {n : ℕ | ∃ j, Separation.ClassesLE (menu j) n} 3 := by
  exact Separation.separation k menu

theorem gap (r : Nat) :
    r + 117 * d3 r ≤ 146 + 117 * lo4 r := by
  exact SharedOrders.gap r

theorem strict (r : Nat) (hr : 147 ≤ r) :
    9 * (r - lo4 r) < 7 * r ∧ d3 r < lo4 r := by
  exact SharedOrders.strict r hr

theorem rounding (r : Nat) (hr : 13 ≤ r) :
    lo4 r ≤ hi4 r ∧ lo4 r ≤ lo5 r ∧ lo5 r ≤ lo6 r ∧ lo6 r < r := by
  exact SharedOrders.rounding r hr

theorem ratio (r : Nat) (hr : 147 ≤ r) :
    (2 ^ (r - lo4 r - 1) : Nat) ^ 117 * 2 ^ (r - 146) ≤
      (2 ^ (r - d3 r - 1) : Nat) ^ 117 := by
  exact SharedOrders.ratio r hr

end Szymanski.Verified
