import VarianceMass

namespace ButterflyWalsh

/-- Combine the three separate unnormalized coefficient estimates. -/
theorem combine_upper (B n A D F V : ℝ) (hB : 1 ≤ B) (hn : 0 < n)
    (hA : A ≤ 384*B^2/n^5) (hD : D ≤ 64*B^3/n^5)
    (hF : F ≤ 96*B^3/n^5) (hV : V ≤ 6*(A+D+F)) :
    V ≤ 408*(2*B)^3/n^5 := by
  have hb : B^2 ≤ B^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg B)]
  have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 384)) (show 0 ≤ n^5 by positivity)
  calc
    V ≤ 6*(384*B^3/n^5+64*B^3/n^5+96*B^3/n^5) := by linarith
    _ = _ := by ring

theorem combine_lower (B n N V : ℝ) (hB : 0 < B) (hn : 0 < n)
    (hN : n/(32*B) ≤ N) (hV : 2*N*(2/n^2)*(B^4/n^4) ≤ V) :
    (2*B)^3/(64*n^5) ≤ V := by
  calc
    _ = 2*(n/(32*B))*(2/n^2)*(B^4/n^4) := by field_simp; ring
    _ ≤ _ := by
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN (by norm_num)) (by positivity)) (by positivity)) hV

end ButterflyWalsh
