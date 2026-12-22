import Dilation.PriceLimits

/-!
Extract a lower test on the window primes with an energy estimate, together with an
upper bound on the whole segment.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- A physical test entirely supported inside the prime window. -/
def Attain (s e b v : ℝ) : Prop := ∃ V : Block, V.capped (exp b) ∧ V.based (window e b) ∧
    exp (tau s b * v) ≤ V.energy s

variable {e b s v : ℝ}

lemma Attain.weaken (hb : 0 < b) (h : Attain s e b v) {u : ℝ} (hu : u ≤ v) :
    Attain s e b u := by
  obtain ⟨V,hc,hd,hv⟩ := h
  exact ⟨V,hc,hd,(exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (tau_pos _ hb).le)).trans hv⟩

lemma gap_enough : ∀ᶠ b in atTop, 4*slack b ≤ exp b := by
  filter_upwards [eventually_ge_atTop 2] with b hb
  have hp : 0 < b := by linarith
  have h := pow_le_pow_left₀ (by norm_num) hb 4
  unfold slack
  field_simp
  linarith

lemma finite_lower (hs : RangeOK s) (he : Narrow e) (h : Precision 0) :
    ∀ᶠ b in atTop, ∀ v : ℝ, (∀ l ∈ prices s, v ≤ proxy s e b l) →
      Attain s e b (v-3/b^3) := by
  have h₁ := need_gap hs he h (l := ell s-1) ⟨le_rfl,by linarith⟩ (by linarith)
  have h₂ := need_gap hs he h (l := ell s+1) ⟨by linarith,le_rfl⟩ (by linarith)
  filter_upwards [eventually_gt_atTop 0, gap_enough, shift_small hs he, variance_small he,
    h₁,h₂,need_ge hs he,(tau_grows hs 3).eventually
      (eventually_ge_atTop (1+4*squareCost s+log 2))] with b hb hd hc hσ hL hR hP hM v hv
  have ht := tau_pos s hb
  have hh : 0 < slack b := by unfold slack;positivity
  have hmin : ∀ t ∈ Set.Icc (priceRate s b (ell s-1)) (priceRate s b (ell s+1)),
      tau s b * (v-2/b^3) ≤ dual s (window e b) (height e b) (budget b) t := by
    intro t hT
    obtain ⟨l,hl,rfl⟩ := prices_interval s b hT
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (hv l hl) _) ht.le).trans (hP l hl).1
  obtain ⟨V,hc',hg',hv'⟩ := dual_block (window_ok e b) hs.pos hh hd hc hσ
    (priceRate_pos s (ell s-1) hb) (priceRate_mono s hb (show ell s-1 < ell s by linarith))
    (priceRate_mono s hb (show ell s < ell s+1 by linarith)) hL hR hmin
  refine ⟨V,hc',hg',(exp_le_exp.mpr ?_).trans hv'⟩
  have he' := (window_ok e b).loss hs
  rw [mul_sub,mul_sub,mul_div_assoc',mul_div_assoc',mul_comm (tau s b) 3,
    mul_comm (tau s b) 2,mul_div_assoc,mul_div_assoc]
  linarith

lemma finite_upper (hs : RangeOK s) (he : Narrow e) :
    ∀ᶠ b in atTop, ∀ l ∈ prices s, ∀ N : ℕ, 0 < N → log N ≤ exp b →
      log (edge s N) ≤ tau s b*(proxy s e b l+3/b^3) := by
  filter_upwards [upper_primes hs he,eventually_ge_atTop 1] with b hp hb l hl N hn hN
  have hb' := zero_lt_one.trans_le hb
  let t := priceRate s b l
  have ht := priceRate_pos s l hb'
  have hh := hp _ (primes_ok N) l hl t (div_le_self ht.le (one_le_pow₀ hb))
  simp only [twoRates,t,ite_self] at hh
  have he' := (log_le_iff_le_exp (edge_pos hs.pos hn)).mpr (nat_upper hs.pos hn ht.le)
  refine he'.trans ((add_le_add hh (mul_le_mul_of_nonneg_left hN ht.le)).trans ?_)
  rw [priceRate_scale,proxy,mul_add,mul_add,mul_div_cancel₀ _ (tau_pos s hb').ne']
  exact le_of_eq (by ring)

lemma Attain.edge (h : Attain s e b v) {N : ℕ} (hN : exp b ≤ log N) :
    tau s b * v ≤ log (Dilation.edge s N) := by
  have hn : 0 < N := Nat.pos_of_ne_zero fun hh => by
    simp [hh] at hN
    exact (exp_pos b).not_ge hN
  obtain ⟨V,hc,_,hv⟩ := h
  let j (i : V.I) : Idx N := ⟨V.idx i,mem_segment.mpr ⟨V.pos i,by
    have hw := (log_le_log_iff (Nat.cast_pos.mpr (V.pos i)) (Nat.cast_pos.mpr hn)).mp
      ((hc i).trans hN)
    exact_mod_cast hw⟩⟩
  have hj : Function.Injective j := fun _ _ he => V.inj (congrArg Subtype.val he)
  have hf := matrix_bound s N (pad j V.coeff)
  rw [pad_mass hj,pad_form hj] at hf
  have hE : 0 < Dilation.edge s N := lt_of_not_ge fun h' =>
    (exp_pos _).not_ge (hv.trans (hf.trans (mul_nonpos_of_nonpos_of_nonneg h'
      (mass_nonneg _))))
  exact (le_log_iff_exp_le hE).mpr (hv.trans (hf.trans (mul_le_of_le_one_right hE.le V.unit)))

end Dilation
