import Dilation.Mesh

/-!
A chord gives the upper estimate. Extending the next chord backwards gives the lower
one. Both errors reduce to the same cubic identity.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {x y z : ℝ}

lemma cubic_upper (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (ht : z-x = 1/16)
    (a : F (x^3) ≤ cubic x + 2/1000) (b : F (z^3) ≤ cubic z + 2/1000) :
    F (y^3) ≤ cubic y + 6/1000 := by
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have hp := sub_pos.mpr (pow_lt_pow_left₀ (show x < z by linarith) hx (by decide : 3 ≠ 0))
  have h := (chord_F hx hxy hyz).trans (add_le_add
    (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (pow_le_pow_left₀ hy hyz 3)))
    (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 3))))
  have e : 237/100 * ((y-x)*(z-y)) ≤ 3/1250 := by
    rw [show z = x+1/16 by linarith]
    nlinarith [sq_nonneg (y-x-1/32)]
  have f : (z-x)*(x*y+x*z+y*z) ≤ 3/2*(z^3-x^3) := by
    have u : x*y+x*z+y*z ≤ 3/2 * (x^2+x*z+z^2) := by
      nlinarith [mul_le_mul_of_nonneg_left hyz hx,mul_le_mul_of_nonneg_right hyz hz,
        sq_nonneg (x-z)]
    nlinarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ z-x by linarith)]
  have hh := mul_le_mul e f (mul_nonneg (sub_nonneg.mpr (hxy.trans hyz)) (by positivity))
    (by norm_num)
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,hh,gap_cubic x y z,hp]

lemma cubic_lower (hx : 0 ≤ x) (hxy : x ≤ y) (ht : y-x ≤ 1/16) (hz : z-y = 1/16)
    (a : cubic y - 3/1000 ≤ F (y^3)) (b : F (z^3) ≤ cubic z + 2/1000) :
    cubic x - 27/1000 ≤ F (x^3) := by
  have hy := hx.trans hxy
  have hyz : y < z := by linarith
  have hzp := hy.trans hyz.le
  have hp := sub_pos.mpr (pow_lt_pow_left₀ hyz hy (by decide : 3 ≠ 0))
  have h := (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr
    (pow_le_pow_left₀ hx (hxy.trans hyz.le) 3))).trans ((chord_F hx hxy hyz.le).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left b
        (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 3)))))
  have e : 237/100 * ((y-x)*(z-y)) ≤ 237/25600 := by rw [hz];linarith
  have f : (z-x)*(x*y+x*z+y*z) ≤ 2*(z^3-y^3) := by
    have u : x*y+x*z+y*z ≤ y^2+y*z+z^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hxy hy,mul_le_mul_of_nonneg_right hxy hzp,
        mul_le_mul_of_nonneg_right hyz.le hzp]
    nlinarith only [mul_le_mul (show z-x ≤ 2*(z-y) by linarith) u
      (by positivity) (by linarith)]
  have g : y^3-x^3 ≤ z^3-y^3 := by
    have u : y^2+x*y+x^2 ≤ z^2+y*z+y^2 := by
      nlinarith [mul_le_mul_of_nonneg_right (hxy.trans hyz.le) hy,
        pow_le_pow_left₀ hx (hxy.trans hyz.le) 2]
    nlinarith only [mul_le_mul (show y-x ≤ z-y by linarith) u (by positivity) (by linarith)]
  have hh := mul_le_mul e f (mul_nonneg (sub_nonneg.mpr (hxy.trans hyz.le)) (by positivity))
    (by norm_num)
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,hh,gap_cubic x y z,hp,g]

theorem cubic_enclosure (hx : 0 < x) (hu : x ≤ 1) :
    cubic x - 27/1000 ≤ F (x^3) ∧ F (x^3) ≤ cubic x + 6/1000 := by
  let n := ⌈16*x⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : n ≤ 16 := Nat.ceil_le.mpr (by push_cast;linarith)
  have hl : x ≤ n/16 := by linarith [show 16*x ≤ n from Nat.le_ceil _]
  have hh : n/16 - x ≤ 1/16 := by
    linarith [show (n:ℝ) < 16*x+1 from Nat.ceil_lt_add_one (by positivity)]
  have H := meshBounds n (by omega) hn
  constructor
  · refine cubic_lower hx.le hl hh ?_ H.1 (meshUpper (n+1) (by omega))
    push_cast;ring
  · refine cubic_upper (by positivity) ?_ hl ?_ (meshUpper (n-1) (by omega)) H.2
    · rw [Nat.cast_sub hn,Nat.cast_one]; linarith
    · rw [Nat.cast_sub hn,Nat.cast_one]; ring

lemma inverse_trial {t : ℝ} (ht : 0 < t) :
    t - 1/2*t^3 ≤ F t⁻¹ := by
  let v : Vec 2 := ![1,t,t^2/2]
  have hv : ∀ i, 0 ≤ v i := by
    intro i
    fin_cases i <;> simp [v,ht.le]; positivity
  have h := gain_bound hv (u := F t⁻¹) fun _ h => le_F h (by positivity)
  have hm : mass v = 1+t^2+t^4/4 := by
    norm_num [mass,v,Fin.sum_univ_succ]; ring
  have he : gain t⁻¹ v = t+t^3/2 := by
    norm_num [v,gain,step,cost,Fin.sum_univ_succ,Fin.castSucc_zero,Fin.castSucc_succ]
    field_simp;ring
  apply le_of_mul_le_mul_right _ (show 0 < mass v by rw [hm];positivity)
  refine le_trans ?_ h
  rw [he,hm]
  nlinarith only [show 0 ≤ t^5 by positivity, show 0 ≤ t^7 by positivity]

end Dilation
