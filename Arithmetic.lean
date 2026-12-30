module
public import Std

@[expose] public section
namespace SharedOrders

def d3 (r : Nat) := (2*r - 3 + 8) / 9
def lo4 (r : Nat) := (3*r - 9 + 12) / 13
def hi4 (r : Nat) := 2*((5*r + 38) / 39)
def lo5 (r : Nat) := (5*r - 17 + 20) / 21
def lo6 (r : Nat) := (r - 4 + 3) / 4

theorem gap (r : Nat) :
    r + 117 * d3 r ≤ 146 + 117 * lo4 r := by
  unfold d3 lo4
  omega

theorem strict (r : Nat) (hr : 147 ≤ r) :
    9 * (r - lo4 r) < 7 * r ∧ d3 r < lo4 r := by
  unfold lo4 d3
  omega

theorem rounding (r : Nat) (hr : 13 ≤ r) :
    lo4 r ≤ hi4 r ∧ lo4 r ≤ lo5 r ∧ lo5 r ≤ lo6 r ∧ lo6 r < r := by
  unfold lo4 hi4 lo5 lo6
  omega

theorem ratio (r : Nat) (hr : 147 ≤ r) :
    (2 ^ (r - lo4 r - 1) : Nat) ^ 117 * 2 ^ (r - 146) ≤
      (2 ^ (r - d3 r - 1) : Nat) ^ 117 := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := gap r
  unfold lo4 d3 at *
  omega

end SharedOrders
