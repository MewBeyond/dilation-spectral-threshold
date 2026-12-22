import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Dilation).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Dilation").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Dilation." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    if modules.contains mod then throw <| IO.userError s!"repeated module {mod}"
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo a =>
        unless a.safety == .safe do throw <| IO.userError s!"unexpected safety flag {c.name}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  unless modules.toList.length == 149 do throw <| IO.userError "module count mismatch"
  for key in [`Dilation.RangeOK.pos, `Dilation.RangeOK.twice, `Dilation.mass_nonneg,
      `Dilation.mass_eq_zero, `Dilation.form_scale, `Dilation.mass_scale,
      `Dilation.Primes.pos, `Dilation.Primes.value_pos, `Dilation.Primes.value_factor,
      `Dilation.Primes.value_inj, `Dilation.Primes.support, `Dilation.value_order,
      `Dilation.digits_val, `Dilation.value_digits, `Dilation.Primes.log_value,
      `Dilation.Primes.log_factor, `Dilation.exp_linear_top, `Dilation.exp_pow_top,
      `Dilation.exp_wins, `Dilation.sqrt_top, `Dilation.exp_sqrt_wins,
      `Dilation.one_over_top, `Dilation.div_log_top, `Dilation.tau_pos,
      `Dilation.tau_grows, `Dilation.tau_top, `Dilation.priceRate_pos,
      `Dilation.priceRate_mono, `Dilation.priceRate_scale, `Dilation.exp_compare,
      `Dilation.small_exp, `Dilation.independent, `Dilation.mean_single,
      `Dilation.mean_off, `Dilation.mean_square, `Dilation.variance_le,
      `Dilation.level_cut, `Dilation.layer_height, `Dilation.slice_integral,
      `Dilation.abs_pair, `Dilation.abs_prod, `Dilation.Quad.nn,
      `Dilation.Quad.congr, `Dilation.Quad.const, `Dilation.Quad.linear,
      `Dilation.Quad.add, `Dilation.Quad.poly, `Dilation.Quad.mul,
      `Dilation.origin_ray, `Dilation.gain_origin, `Dilation.cost_nn,
      `Dilation.cost_le, `Dilation.step_nn, `Dilation.step_le,
      `Dilation.step_sq_le, `Dilation.gain_le_two, `Dilation.gain_le_inv,
      `Dilation.gain_scale, `Dilation.gain_bound, `Dilation.vec_ae,
      `Dilation.vec_id, `Dilation.vec_inner, `Dilation.vec_norm,
      `Dilation.vec_add, `Dilation.vec_sub, `Dilation.vec_mul,
      `Dilation.vec_sum, `Dilation.preserves, `Dilation.Square.dilate,
      `Dilation.vec_dilate, `Dilation.power_dilate, `Dilation.le_cap] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.cap_le, `Dilation.cap_nn, `Dilation.exists_gt_cap,
      `Dilation.le_F, `Dilation.F_le, `Dilation.F_nn,
      `Dilation.cap_le_F, `Dilation.F_le_two, `Dilation.F_le_inv,
      `Dilation.F_anti, `Dilation.F_convex, `Dilation.F_cont,
      `Dilation.F_at, `Dilation.F_ge_trial, `Dilation.F_large,
      `Dilation.F_small, `Dilation.F_pos, `Dilation.continuous_li_density,
      `Dilation.interval_li, `Dilation.Li_pos, `Dilation.Li_deriv,
      `Dilation.div_log_deriv, `Dilation.eventual_deriv_lower, `Dilation.Li_relative,
      `Dilation.exp_cubic, `Dilation.log_quad, `Dilation.log_linear,
      `Dilation.Quad.change, `Dilation.Quad.from_zero, `Dilation.Quad.exponential,
      `Dilation.Quad.logarithm, `Dilation.Quad.scale, `Dilation.Quad.diff,
      `Dilation.Quad.motion, `Dilation.int_cont, `Dilation.sq_cont,
      `Dilation.eChar_norm, `Dilation.eChar_dilate, `Dilation.eChar_orth,
      `Dilation.eChar_int, `Dilation.tone_cont, `Dilation.tone_complex,
      `Dilation.tone_dilate, `Dilation.hat_int, `Dilation.hat_neg,
      `Dilation.tone_hat, `Dilation.hat_inner, `Dilation.tone_inner,
      `Dilation.tone_power, `Dilation.cosine_cont, `Dilation.cosine_int,
      `Dilation.cosine_product, `Dilation.cosine_dot, `Dilation.mode_cont,
      `Dilation.centeredMode_ne, `Dilation.mode_bound, `Dilation.piece_nn,
      `Dilation.slide, `Dilation.piece_mass, `Dilation.piece_step,
      `Dilation.piece_cost, `Dilation.band_replicas, `Dilation.cap_cut,
      `Dilation.Jet.congr, `Dilation.Jet.const, `Dilation.Jet.coord,
      `Dilation.Jet.add, `Dilation.Jet.scale, `Dilation.Jet.mul,
      `Dilation.Jet.scaled_exp, `Dilation.Jet.exponential, `Dilation.chain_symm] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.chain_diag, `Dilation.chain_nn, `Dilation.far_nn,
      `Dilation.geo_subsum, `Dilation.far_row, `Dilation.far_col,
      `Dilation.form_nn, `Dilation.form_le, `Dilation.form_add,
      `Dilation.form_flip, `Dilation.chain_split, `Dilation.chain_second,
      `Dilation.moment_zero, `Dilation.rho_pos, `Dilation.rho_cont,
      `Dilation.rho_left, `Dilation.rho_right, `Dilation.rho_integrable,
      `Dilation.H_left, `Dilation.H_right, `Dilation.H_pos,
      `Dilation.pencil_F, `Dilation.F_pencil, `Dilation.pencil_first,
      `Dilation.StrongPencil.pos, `Dilation.mass_tail, `Dilation.pencil_tail,
      `Dilation.pivot_forward, `Dilation.pivot_backward, `Dilation.pivot_safe,
      `Dilation.hit_cont, `Dilation.hit_nn, `Dilation.hit_cap,
      `Dilation.hit_zero, `Dilation.hit_minor, `Dilation.Residue.size_pos,
      `Dilation.Residue.size_le, `Dilation.Residue.gain_le, `Dilation.Residue.after_size,
      `Dilation.Residue.gain_law, `Dilation.cross_comm, `Dilation.cross_expand,
      `Dilation.cross_psd, `Dilation.kron_eq, `Dilation.bound_kron,
      `Dilation.audit_start, `Dilation.audit_next, `Dilation.pivot_cast,
      `Dilation.auditPivot_sound, `Dilation.audit_F, `Dilation.power_exp,
      `Dilation.rho_power_le, `Dilation.radius, `Dilation.moment_majorant,
      `Dilation.moment_integrable, `Dilation.moment_deriv, `Dilation.H_deriv,
      `Dilation.rays_compact, `Dilation.cap_attained, `Dilation.mix_sq,
      `Dilation.mix_ray, `Dilation.mix_cost, `Dilation.mix_step,
      `Dilation.Ray.chain_bounds, `Dilation.Ray.chain_first, `Dilation.Ray.chain_log,
      `Dilation.Ray.weighted, `Dilation.Ray.tilted_upper, `Dilation.form_abs,
      `Dilation.chain_upper, `Dilation.mean_int, `Dilation.mean_gain] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.tolerance_pos, `Dilation.select_choice, `Dilation.pad_apply,
      `Dilation.pad_out, `Dilation.pad_sum, `Dilation.pad_mass,
      `Dilation.pad_form, `Dilation.bound_pullback, `Dilation.pad_tilt,
      `Dilation.Ray.pair, `Dilation.pairMean_swap, `Dilation.law_shift,
      `Dilation.pairMean_gap, `Dilation.meanLog_deriv, `Dilation.centered_identity,
      `Dilation.centered_int, `Dilation.centered_value, `Dilation.layer_comparison,
      `Dilation.layer_variance, `Dilation.curvature, `Dilation.meshTable,
      `Dilation.meshBounds, `Dilation.meshUpper, `Dilation.chord_F,
      `Dilation.gap_cubic, `Dilation.sign_sq, `Dilation.sign_toggle,
      `Dilation.sign_same, `Dilation.signed_toggle, `Dilation.toggle_mean,
      `Dilation.sign_moments, `Dilation.stair_norm, `Dilation.stair_cross,
      `Dilation.chain_gram, `Dilation.stair_ne, `Dilation.stair_support,
      `Dilation.TwoInt.add, `Dilation.TwoInt.scale, `Dilation.half_integral,
      `Dilation.exp_left, `Dilation.exp_right, `Dilation.wheel_inj,
      `Dilation.wheel_norm, `Dilation.wheel_zero, `Dilation.wheel_add,
      `Dilation.unit_conj, `Dilation.orth_shift, `Dilation.wheel_pow,
      `Dilation.wheel_orth, `Dilation.hLog_deriv, `Dilation.hLog_deriv₂,
      `Dilation.mulH_deriv, `Dilation.layer_deriv, `Dilation.layer_increasing,
      `Dilation.layer_convex, `Dilation.hLog_convex, `Dilation.Phi_deriv,
      `Dilation.Phi_strict, `Dilation.form_dot, `Dilation.form_diag,
      `Dilation.axes_mul, `Dilation.mul_axes, `Dilation.diag_form,
      `Dilation.mass_axes, `Dilation.mass_from, `Dilation.form_from,
      `Dilation.eigenvector_test, `Dilation.top_ge, `Dilation.top_attained,
      `Dilation.top_bound, `Dilation.bound_top, `Dilation.mass_pos] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.cubic_upper, `Dilation.cubic_lower, `Dilation.cubic_enclosure,
      `Dilation.inverse_trial, `Dilation.Supported.mul, `Dilation.Supported.divisor,
      `Dilation.Supported.out, `Dilation.phase_norm, `Dilation.phase_one,
      `Dilation.phase_mul, `Dilation.phase_add, `Dilation.phase_at,
      `Dilation.phase_distinct, `Dilation.phase_orth, `Dilation.real_average,
      `Dilation.conj_average, `Dilation.spin_zero, `Dilation.spin_mod,
      `Dilation.spin_two, `Dilation.spin_four, `Dilation.roll_eq,
      `Dilation.roll_cont, `Dilation.toss_cont, `Dilation.toss_second,
      `Dilation.toss_fourth, `Dilation.roll_integral, `Dilation.toss_sq,
      `Dilation.toss_energy, `Dilation.toss_energy_fourth, `Dilation.toss_weighted,
      `Dilation.gram_sum, `Dilation.gram_psd, `Dilation.gram_symm,
      `Dilation.tensor_gram, `Dilation.bound_transport, `Dilation.bound_tensor,
      `Dilation.half_in, `Dilation.Phi_left, `Dilation.Phi_right,
      `Dilation.unique_crossing, `Dilation.a₀_mem, `Dilation.Phi_zero,
      `Dilation.s₀_range, `Dilation.RangeOK.q_pos, `Dilation.RangeOK.q_lb,
      `Dilation.RangeOK.q_ub, `Dilation.RangeOK.a_mem, `Dilation.RangeOK.a_pos,
      `Dilation.RangeOK.sq_eq, `Dilation.RangeOK.sa_eq, `Dilation.q_eq,
      `Dilation.alpha_anti, `Dilation.alpha_s₀, `Dilation.Phi_sign_lt,
      `Dilation.Phi_sign_gt, `Dilation.form_damp, `Dilation.damp_gram,
      `Dilation.primeBound_nn, `Dilation.bound_damped, `Dilation.tensor_chain,
      `Dilation.left_values, `Dilation.right_values, `Dilation.left_point,
      `Dilation.right_point, `Dilation.H_enclosure, `Dilation.moment_enclosure,
      `Dilation.vanish_some, `Dilation.below_high, `Dilation.minmax_lower,
      `Dilation.minmax_upper, `Dilation.pair_variance, `Dilation.price_pos] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.keep_pair, `Dilation.two_tails, `Dilation.pair_projection,
      `Dilation.mass_joint, `Dilation.mass_keep, `Dilation.centre_gap,
      `Dilation.log_price, `Dilation.synthC_expand, `Dilation.point_mean,
      `Dilation.integral_mean, `Dilation.centered_power, `Dilation.weighted_scatter,
      `Dilation.toss_select, `Dilation.centered_sum, `Dilation.spectrum_scatter,
      `Dilation.cosine_square, `Dilation.cosine_cost, `Dilation.transform,
      `Dilation.H_integral, `Dilation.density_scale, `Dilation.change_density,
      `Dilation.density_value, `Dilation.J_eq, `Dilation.decay_pos,
      `Dilation.decay_lt_one, `Dilation.decay_eq, `Dilation.decay_mul,
      `Dilation.decay_anti, `Dilation.G_eq, `Dilation.G_symm,
      `Dilation.G_diag, `Dilation.G_pos, `Dilation.exp_dist,
      `Dilation.Primes.kernel, `Dilation.Primes.damping, `Dilation.two_roots,
      `Dilation.pairs_kernel, `Dilation.tensor_test, `Dilation.swapped_test,
      `Dilation.fourth_paired, `Dilation.Block.pos, `Dilation.Block.energy_nn,
      `Dilation.pad_keep, `Dilation.makeBlock_capped, `Dilation.makeBlock_based,
      `Dilation.makeBlock_eq, `Dilation.block_retention, `Dilation.block_profit,
      `Dilation.bound_embed, `Dilation.Primes.compress, `Dilation.Primes.uniform,
      `Dilation.modulation_mean, `Dilation.joint_orth, `Dilation.modulation_mul,
      `Dilation.main_cont, `Dilation.main_second, `Dilation.main_squared,
      `Dilation.main_fourth, `Dilation.main_fourth_le, `Dilation.scaleJ_pos,
      `Dilation.leadJ_pos, `Dilation.C_pos, `Dilation.J_positive,
      `Dilation.q_ell, `Dilation.stationarity, `Dilation.cstar_formula,
      `Dilation.leadJ_add, `Dilation.strict_main, `Dilation.C_inf,
      `Dilation.discrete_integral, `Dilation.head_decay, `Dilation.tail_decay] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.exp_for_left, `Dilation.exp_for_right, `Dilation.sign_at_left,
      `Dilation.sign_at_right, `Dilation.crossing_bracket, `Dilation.special_fourth,
      `Dilation.edge_bracket, `Dilation.leadJ_deriv, `Dilation.A₁_deriv,
      `Dilation.bend_pos, `Dilation.bend_eq, `Dilation.uMean_eq,
      `Dilation.firstTerm_eq, `Dilation.firstTerm_neg, `Dilation.firstTerm_pos,
      `Dilation.firstTerm_zero, `Dilation.second_at_zero, `Dilation.secondTerm_pos,
      `Dilation.gram_triangular, `Dilation.Primes.positive, `Dilation.score_eq,
      `Dilation.score_le, `Dilation.dual_eq, `Dilation.dual_cont,
      `Dilation.logMean_nn, `Dilation.logMean_le, `Dilation.balance,
      `Dilation.dual_min, `Dilation.mirror_unique, `Dilation.reflected_product,
      `Dilation.mirror_cont, `Dilation.mirror_exact, `Dilation.budget_duality,
      `Dilation.dual_block, `Dilation.leadJ_jet, `Dilation.main_jet,
      `Dilation.mean_jet, `Dilation.A₁_jet, `Dilation.A₂_jet,
      `Dilation.square_shift, `Dilation.model_expansion, `Dilation.mem_segment,
      `Dilation.card_segment, `Dilation.seg_nonempty, `Dilation.idx_pos,
      `Dilation.idx_le, `Dilation.mem_primes, `Dilation.primes_ok,
      `Dilation.factors_le, `Dilation.matrix_symm, `Dilation.definite,
      `Dilation.eigen_pos, `Dilation.edge_pos, `Dilation.eigen_count,
      `Dilation.matrix_bound, `Dilation.edge_le, `Dilation.nat_upper,
      `Dilation.warp_quad, `Dilation.trans_quad, `Dilation.spread_quad,
      `Dilation.numer_quad, `Dilation.warp_error, `Dilation.centre_price,
      `Dilation.model_cont, `Dilation.optimum_cont, `Dilation.model_zero,
      `Dilation.optimum_zero, `Dilation.cubic_absorb, `Dilation.model_min,
      `Dilation.Li_bounds, `Dilation.PNT.relative, `Dilation.PNT.precision] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.QuantPNT.precision, `Dilation.U_deriv, `Dilation.jacobianU_ge,
      `Dilation.U_left, `Dilation.U_right, `Dilation.U_mag,
      `Dilation.transPoly_eq, `Dilation.spread_eq, `Dilation.warpBound_nn,
      `Dilation.densityRatio_bound, `Dilation.density_cont, `Dilation.density_pos,
      `Dilation.density_anti, `Dilation.density_first, `Dilation.density_second,
      `Dilation.density_polynomial, `Dilation.weight_value, `Dilation.mem_to,
      `Dilation.primesTo_ok, `Dilation.band_ok, `Dilation.mem_band,
      `Dilation.primeBand_card, `Dilation.heads_integral, `Dilation.heads_value,
      `Dilation.slice_value, `Dilation.envelope_nn, `Dilation.envelope_cont,
      `Dilation.envelope_integrable, `Dilation.density_envelope, `Dilation.weight_bound,
      `Dilation.prime_abel, `Dilation.major_nn, `Dilation.tail_weight,
      `Dilation.outside_integral, `Dilation.Narrow.in_band, `Dilation.Narrow.band_pos,
      `Dilation.Narrow.endpoint, `Dilation.warped_band, `Dilation.weight_tail_bound,
      `Dilation.transfer_error, `Dilation.shift_positive, `Dilation.logKernel_cont,
      `Dilation.logKernel_eq, `Dilation.intError_nn, `Dilation.integral_cubic,
      `Dilation.xLo_pos, `Dilation.xHi_pos, `Dilation.Narrow.gap,
      `Dilation.Narrow.xLo_top, `Dilation.Narrow.xHi_top, `Dilation.Narrow.loHi,
      `Dilation.window_ok, `Dilation.mem_window, `Dilation.core_nn,
      `Dilation.core_le, `Dilation.core_tail, `Dilation.core_anti,
      `Dilation.decay_cont, `Dilation.core_cont, `Dilation.squareCost_pos,
      `Dilation.rowCost_pos, `Dilation.prime_one, `Dilation.prime_denom,
      `Dilation.decay_sq, `Dilation.Primes.squares, `Dilation.Primes.loss,
      `Dilation.Primes.row_cost, `Dilation.Primes.core_head, `Dilation.Primes.core_far,
      `Dilation.core_scaled, `Dilation.core_integral, `Dilation.boundary_cost] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.small_primes, `Dilation.far_comparison, `Dilation.far_primes,
      `Dilation.core_near, `Dilation.upper_primes, `Dilation.Precision.window,
      `Dilation.mainIntegral_bound, `Dilation.prime_compare, `Dilation.proxy_estimate,
      `Dilation.finite_geo, `Dilation.Primes.box_sum, `Dilation.Primes.rankin,
      `Dilation.height_low, `Dilation.height_high, `Dilation.window_log,
      `Dilation.window_card, `Dilation.window_decay, `Dilation.shift_small,
      `Dilation.variance_rate, `Dilation.variance_small, `Dilation.retention_rate,
      `Dilation.choose_narrow, `Dilation.rankin_cost, `Dilation.sparse_bound,
      `Dilation.Block.window_friable, `Dilation.Block.sparse, `Dilation.cap_error,
      `Dilation.slack_small, `Dilation.need_ge, `Dilation.outside_factors,
      `Dilation.Primes.part_pos, `Dilation.Primes.part_based, `Dilation.Primes.part_dvd,
      `Dilation.Primes.split_eq, `Dilation.Primes.log_part, `Dilation.Primes.split_log,
      `Dilation.discard_le, `Dilation.Precision.zero, `Dilation.cube_vanish,
      `Dilation.inv_vanish, `Dilation.model_tends, `Dilation.optimum_tends,
      `Dilation.proxy_tends, `Dilation.need_tends, `Dilation.need_gap,
      `Dilation.prices_interval, `Dilation.Attain.weaken, `Dilation.gap_enough,
      `Dilation.finite_lower, `Dilation.finite_upper, `Dilation.Attain.edge,
      `Dilation.Enclose.edge_error, `Dilation.sandwich, `Dilation.leading_window,
      `Dilation.sharp_window, `Dilation.loglog_pos, `Dilation.exp_loglog,
      `Dilation.T_eq, `Dilation.T_pos, `Dilation.log_nat_top,
      `Dilation.loglog_top, `Dilation.T_top, `Dilation.tenth,
      `Dilation.edge_limit, `Dilation.edge_precision, `Dilation.edge_expansion,
      `Dilation.G_self, `Dilation.fresh_window, `Dilation.Fresh.inj,
      `Dilation.Fresh.kernel, `Dilation.initial_prime, `Dilation.initial_sub] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.discard_estimate, `Dilation.rates_cost, `Dilation.count_cut,
      `Dilation.divWeight_nn, `Dilation.divWeight_diag, `Dilation.divWeight_rpow,
      `Dilation.divWeight_mul, `Dilation.gcd_log, `Dilation.G_lcm,
      `Dilation.divWeight_product, `Dilation.divGram_nn, `Dilation.divGram_lower,
      `Dilation.place_top, `Dilation.exp_place, `Dilation.tau_add,
      `Dilation.offset_ratio, `Dilation.tau_ratio, `Dilation.T_ratio,
      `Dilation.depth_pos, `Dilation.depth_eq, `Dilation.depth_lt,
      `Dilation.charge_nn, `Dilation.charge_mono, `Dilation.tau_mono,
      `Dilation.T_upper, `Dilation.T_fraction, `Dilation.primeMatrix_value,
      `Dilation.primeMatrix_form, `Dilation.gap_pos, `Dilation.primeMatrix_bound,
      `Dilation.lift_mass, `Dilation.Fresh.replicaForm, `Dilation.Fresh.replicaPos,
      `Dilation.Block.mass_pos, `Dilation.lifted_count, `Dilation.cutCost_limit,
      `Dilation.cutCost_eq, `Dilation.count_upper, `Dilation.zetaBound_pos,
      `Dilation.decay_total, `Dilation.divWeight_total, `Dilation.divGram_upper,
      `Dilation.divGram_gap, `Dilation.strict_saving, `Dilation.critical_saving,
      `Dilation.price_gap, `Dilation.two_power_top, `Dilation.dyadic_price,
      `Dilation.Budget.dyadic, `Dilation.supply_ok, `Dilation.mem_supply,
      `Dilation.supply_log, `Dilation.many_primes, `Dilation.supply_size,
      `Dilation.supply_far, `Dilation.fresh_supply, `Dilation.replica_log,
      `Dilation.count_replica, `Dilation.count_lower, `Dilation.overlap_upper,
      `Dilation.lcm_index, `Dilation.overlap_lower, `Dilation.packet_cont,
      `Dilation.trig_sq, `Dilation.packet_vec, `Dilation.packet_power,
      `Dilation.packet_le, `Dilation.trig_diff, `Dilation.packetTail_zero,
      `Dilation.Envelope.synth, `Dilation.Synth.error, `Dilation.D_apply] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.divisor_formula, `Dilation.convD_eq, `Dilation.D_real,
      `Dilation.D_abs, `Dilation.gram_apply_le, `Dilation.D_upper,
      `Dilation.divGram_apply, `Dilation.D_block, `Dilation.Block.pool_one,
      `Dilation.Block.pool_cases, `Dilation.Block.pool_pos, `Dilation.Block.support,
      `Dilation.Block.modes_supported, `Dilation.Block.pool_ratio, `Dilation.Block.amp_nn,
      `Dilation.Block.label_supported, `Dilation.Block.cell_inj, `Dilation.Block.cell_mass,
      `Dilation.Block.load_eq, `Dilation.Block.energy_le_load, `Dilation.missed_pair,
      `Dilation.Block.le_edge, `Dilation.buffer_block, `Dilation.D_one,
      `Dilation.count_bounds, `Dilation.count_positive, `Dilation.count_limit,
      `Dilation.hat_ae, `Dilation.hat_ext, `Dilation.trig_hat,
      `Dilation.Synth.hat_nat, `Dilation.Synth.admissible, `Dilation.Admissible.series,
      `Dilation.packet_dilate, `Dilation.trig_corr, `Dilation.Synth.corr,
      `Dilation.trig_bound, `Dilation.gram_bound, `Dilation.Block.height_pos,
      `Dilation.Block.row_le, `Dilation.Block.col_le, `Dilation.Block.label_le,
      `Dilation.Block.pair_le, `Dilation.Block.single_le, `Dilation.Block.mirror_le,
      `Dilation.Block.primary_cont, `Dilation.Block.mirror_continuous, `Dilation.Block.primary_second,
      `Dilation.Block.primary_fourth, `Dilation.Block.mirror_small, `Dilation.retreat_top,
      `Dilation.retreat_bounds, `Dilation.retreat_gap, `Dilation.tau_retreat,
      `Dilation.coarse_edge, `Dilation.retreat_budget, `Dilation.size_idx,
      `Dilation.eigen_ordered, `Dilation.ordered_decreasing, `Dilation.ordered_positive,
      `Dilation.matrix_definite, `Dilation.ordered_charpoly, `Dilation.ordered_top,
      `Dilation.levelCount_eq, `Dilation.count_power, `Dilation.standard_pi,
      `Dilation.cosine_envelope, `Dilation.cosine_formula, `Dilation.cosine_exists,
      `Dilation.IsCosine.admissible, `Dilation.cosine_trig, `Dilation.IsCosine.corr_lower] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.Block.signal_cont, `Dilation.Block.signal_second, `Dilation.Block.signal_weight,
      `Dilation.Block.signal_fourth, `Dilation.Block.penalty_nn, `Dilation.Block.phase_choice,
      `Dilation.D_log_upper, `Dilation.D_log_lower, `Dilation.D_lower_level,
      `Dilation.divisor_limit, `Dilation.combo_sq, `Dilation.combo_vec,
      `Dilation.combo_power, `Dilation.Block.cosine_power, `Dilation.GramBound.test,
      `Dilation.chunk_eq, `Dilation.chunk_sq, `Dilation.series_sq,
      `Dilation.GramBound.chunks, `Dilation.opt_bound, `Dilation.retreat_inverse,
      `Dilation.retreat_optimum, `Dilation.retreat_stable, `Dilation.control_start,
      `Dilation.control_next, `Dilation.prefix_split, `Dilation.prefix_le,
      `Dilation.control_nn, `Dilation.prefix_set, `Dilation.prefix_sq,
      `Dilation.control_sq, `Dilation.vec_abs, `Dilation.power_max,
      `Dilation.Block.combo_cont, `Dilation.Block.poly_cont, `Dilation.Block.poly_expand,
      `Dilation.Block.sum_coeff, `Dilation.Block.poly_mass, `Dilation.Block.poly_scatter,
      `Dilation.D_lower_cubic, `Dilation.divisor_expansion, `Dilation.cross_inj,
      `Dilation.disjoint_power, `Dilation.isolated_packet, `Dilation.isolated_le,
      `Dilation.unit_restrict, `Dilation.reduce_preserving, `Dilation.reduce_repr,
      `Dilation.repr_reduce, `Dilation.repr_preserving, `Dilation.int_line,
      `Dilation.line_hat, `Dilation.line_periodic, `Dilation.decay_integer,
      `Dilation.line_class, `Dilation.RealClass.lift, `Dilation.natural_eq,
      `Dilation.Block.crude, `Dilation.Block.drift_sq, `Dilation.Block.drift_power,
      `Dilation.Block.poly_large, `Dilation.prefix_mono, `Dilation.GramBound.maximal,
      `Dilation.combo_tendsto, `Dilation.packet_remove, `Dilation.outside_bound,
      `Dilation.cutD_pos, `Dilation.cutD_size, `Dilation.choose_scales,
      `Dilation.copy_tail, `Dilation.copy_card, `Dilation.dyadic_limit] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.ae_subsequence, `Dilation.ae_sum_of_vec, `Dilation.majorant_bound,
      `Dilation.global_convergence, `Dilation.real_pair, `Dilation.Block.script_norm,
      `Dilation.Block.script_one, `Dilation.Block.test_mass, `Dilation.Block.real_mass,
      `Dilation.Block.script_pair, `Dilation.Block.script_sum, `Dilation.power_pair,
      `Dilation.power_div, `Dilation.Block.reflection_cont, `Dilation.Block.reflection_bound,
      `Dilation.Block.fit_identity, `Dilation.Block.completion_loss, `Dilation.residue_decay,
      `Dilation.infinite_hits, `Dilation.ae_vanish, `Dilation.mean_square_line,
      `Dilation.onLine_limit, `Dilation.Converges.line, `Dilation.cosineSeries_eq,
      `Dilation.IsCosine.line, `Dilation.control_summable, `Dilation.universal_strict,
      `Dilation.universal_critical, `Dilation.Lot.pos, `Dilation.Ordered.sep,
      `Dilation.Ordered.unique, `Dilation.Cheap.fee, `Dilation.Cheap.of_log,
      `Dilation.finite_ceiling, `Dilation.finite_price, `Dilation.Ordered.complete,
      `Dilation.smallFee_pos, `Dilation.Ordered.realization, `Dilation.copy_room,
      `Dilation.copy_price, `Dilation.copy_high, `Dilation.Ordered.inj,
      `Dilation.Ordered.join, `Dilation.Ordered.gaps, `Dilation.Ordered.bill,
      `Dilation.Lot.fee_mono, `Dilation.Ordered.budget, `Dilation.segment_eq_Ioc,
      `Dilation.series_sub, `Dilation.Ordered.diff, `Dilation.Ordered.norm_diff,
      `Dilation.phase_lot, `Dilation.copy_mass, `Dilation.copy_combo,
      `Dilation.copy_drift, `Dilation.Synth.unique, `Dilation.combo_same,
      `Dilation.Fresh.replica_pos, `Dilation.cosine_lot, `Dilation.eventual_correction,
      `Dilation.phase_price, `Dilation.little_norm, `Dilation.actual_hits,
      `Dilation.Ordered.unbounded, `Dilation.concatenate, `Dilation.generations,
      `Dilation.headroom_limits, `Dilation.cosine_feasible, `Dilation.simultaneous_cosine,
      `Dilation.adaptive_feasible, `Dilation.adaptive_critical, `Dilation.Budget.absolute] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Dilation.majorized_series, `Dilation.cosine_comparison, `Dilation.cosine_critical,
      `Dilation.line_norm, `Dilation.UnboundedL2.line, `Dilation.UnboundedBoth.line,
      `Dilation.cosine_lift, `Dilation.same_cosine, `Dilation.zeta_piece,
      `Dilation.zeta_converges, `Dilation.multiples, `Dilation.divisor_gram_exact,
      `Dilation.overlap_exact, `Dilation.overlap_limit, `Dilation.IsCosine.corr_exact,
      `Dilation.line_correlation, `Dilation.cosine_gram_exact, `Dilation.gram_exact_bound,
      `Dilation.theoremTwoA, `Dilation.theoremTwoB, `Dilation.critical_positive,
      `Dilation.critical_negative, `Dilation.cosine_real, `Dilation.LargeNorm.excludes,
      `Dilation.LargePoint.excludes, `Dilation.inf_criterion, `Dilation.critical_infima,
      `Dilation.Paper.prime_input, `Dilation.Paper.quantitative_input, `Dilation.Paper.range_convention,
      `Dilation.Paper.scale_convention, `Dilation.Paper.entry, `Dilation.Paper.ray_convention,
      `Dilation.Paper.sharp_constant, `Dilation.Paper.class_convention, `Dilation.Paper.budget_convention,
      `Dilation.Paper.natural_order, `Dilation.Paper.theorem_one_a, `Dilation.Paper.theorem_one_b,
      `Dilation.Paper.theorem_two_a, `Dilation.Paper.theorem_two_b, `Dilation.Paper.theorem_two_infima,
      `Dilation.Paper.crossing_formula, `Dilation.Paper.theorem_three_a, `Dilation.Paper.correction,
      `Dilation.Paper.correction_signs, `Dilation.Paper.theorem_three_b, `Dilation.Paper.theorem_three_c_below,
      `Dilation.Paper.theorem_three_c_above, `Dilation.Paper.corollary_one, `Dilation.Paper.corollary_one_precise,
      `Dilation.Paper.coefficient_integrals, `Dilation.Paper.quantitative_implies_classical] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
