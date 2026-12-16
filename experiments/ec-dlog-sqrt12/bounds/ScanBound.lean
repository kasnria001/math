import Init

/-!
Pure algebra for the cost envelope. This file is independent of Mathlib.
No assumptions about curves or a machine implementation are made here.
-/

namespace ScanBound
open Lean.Grind Std
open Lean.Grind.OrderedRing Lean.Grind.OrderedAdd

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

-- y = log₂ Y, l = log₂ n. This is the squared, denominator-free bound
-- for twice the logarithm of the second summand, for each choice of d.
theorem profile_floor {n d y l : R} (hcap : n ≤ d * y) (hl : 0 ≤ l) :
    48 * n * l ≤ (12 * y + d * l)^2 := by
  have := sq_nonneg (a := 12*y - d*l)
  have := mul_le_mul_of_nonneg_right hcap hl
  grind

private theorem product_le {x y X Y : R}
    (hx : x ≤ X) (hy : y ≤ Y) (h₁ : 0 ≤ y) (h₂ : 0 ≤ X) :
    x*y ≤ X*Y :=
  le_trans (mul_le_mul_of_nonneg_right hx h₁) (mul_le_mul_of_nonneg_left hy h₂)

theorem scan_split {H u v w G S N L A : R}
    (hh : 16 ≤ H) (hu : v ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hg : G ≤ H*u) (hs : S ≤ H*v) (hn : N ≤ H*v)
    (hl : L ≤ H*w) (ha : A ≤ H)
    (s : 0 ≤ S) (l : 0 ≤ L) (a : 0 ≤ A) :
    H*((G+N+1)*(1+S+A) + N*(L+1)*(1+A)) ≤
      (5*H^3 + 5*H^2 + H)*(u*v) + (H^4 + H^3)*(v*w) := by
  have h0 : 0 ≤ H := by grind
  have hv0 : 0 ≤ H*v := mul_nonneg h0 (by grind)
  have hvu := mul_le_mul_of_nonneg_left hu h0
  have left : (G+N+1)*(1+S+A) ≤ ((2*H+1)*u)*((2*H+1)*v) := by
    apply product_le
    · grind
    · have := mul_le_mul_of_nonneg_left hv h0
      grind
    · grind
    · exact mul_nonneg (by grind) (by grind)
  have localCount : N*(L+1) ≤ H*v*(H*w+u) :=
    product_le hn (by grind) (by grind) hv0
  have right : N*(L+1)*(1+A) ≤ H*v*(H*w+u)*(1+H) := by
    have : 0 ≤ H*w := mul_nonneg h0 (by grind)
    exact product_le localCount (by grind) (by grind) (mul_nonneg hv0 (by grind))
  calc
    _ ≤ H*(((2*H+1)*u)*((2*H+1)*v) + H*v*(H*w+u)*(1+H)) :=
      mul_le_mul_of_nonneg_left (add_le_add left right) h0
    _ = _ := by grind

theorem outer_le {H : R} (hh : 16 ≤ H) :
    5*H^3 + 5*H^2 + H ≤ H^4 := by
  have h0 : 0 ≤ H := by grind
  have h1 := mul_le_mul_of_nonneg_right hh h0
  have h2 := mul_le_mul_of_nonneg_right h1 h0
  have h3 := mul_le_mul_of_nonneg_right h2 h0
  grind

theorem scan_uniform {H u v w G S N L A : R}
    (hh : 16 ≤ H) (hu : v ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hg : G ≤ H*u) (hs : S ≤ H*v) (hn : N ≤ H*v)
    (hl : L ≤ H*w) (ha : A ≤ H)
    (s : 0 ≤ S) (l : 0 ≤ L) (a : 0 ≤ A) :
    H*((G+N+1)*(1+S+A) + N*(L+1)*(1+A)) ≤
      (H^4 + H^3)*(u*v + v*w) := by
  have h0 : 0 ≤ H := by grind
  have h3 : 0 ≤ H^3 := by
    have := mul_nonneg (sq_nonneg (a := H)) h0
    grind
  have hc : 5*H^3 + 5*H^2 + H ≤ H^4 + H^3 := by
    have := outer_le hh
    grind
  have hvu : 0 ≤ u*v := mul_nonneg (by grind) (by grind)
  apply le_trans (scan_split hh hu hv hw hg hs hn hl ha s l a)
  have := mul_le_mul_of_nonneg_right hc hvu
  grind

-- In the abstract ordered-field setting, it suffices to test the proposed
-- uniform coefficient on the slice u=v=1 with all counts at their upper limits.
theorem scan_sharp {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] {H b : K} (hh : 16 ≤ H)
    (bound : ∀ w : K, 1 ≤ w →
      H*((H+H+1)*(1+H+H) + H*(H*w+1)*(1+H)) ≤ b*(1+w)) :
    H^4 + H^3 ≤ b := by
  have h0 : 0 ≤ H := by grind
  have h2 := sq_nonneg (a := H)
  have h3 : 0 ≤ H^3 := by
    have := mul_nonneg h2 h0
    grind
  have h4 := sq_nonneg (a := H^2)
  let c := H^4 + H^3
  have hc : 0 ≤ c := by unfold c; grind
  apply Classical.byContradiction
  intro h
  have hp : 0 < c-b := by unfold c; grind
  let r := c / (c-b)
  have hr : 0 ≤ r := by
    rw [show r = c * (c-b)⁻¹ from Field.div_eq_mul_inv _ _]
    exact mul_nonneg hc (Field.IsOrdered.inv_nonneg_iff.mpr (le_of_lt hp))
  have he : r * (c-b) = c := Field.div_mul_cancel (by grind)
  have ht := bound (1+r) (by grind)
  unfold c at he
  grind

#print axioms profile_floor
#print axioms scan_split
#print axioms scan_uniform
#print axioms scan_sharp
end ScanBound
