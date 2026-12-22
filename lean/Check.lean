import Conventions

/-! Definitions, public statements and their complete dependency reports. -/

#print Dilation.RangeOK
#print Dilation.mass
#print Dilation.form
#print Dilation.Primes
#print Dilation.Box
#print Dilation.value
#print Dilation.digits
#print Dilation.tau
#print Dilation.priceRate
#print Dilation.Law
#print Dilation.joint
#print Dilation.slice
#print Dilation.Quad
#print Dilation.Small
#print Dilation.Ray
#print Dilation.Vec
#print Dilation.step
#print Dilation.cost
#print Dilation.gain
#print Dilation.origin
#print Dilation.Torus
#print Dilation.haar
#print Dilation.H₂
#print Dilation.Square
#print Dilation.vec
#print Dilation.power
#print Dilation.F
#print Dilation.cap
#print Dilation.Li
#print Dilation.Quad.expBound
#print Dilation.eChar
#print Dilation.tone
#print Dilation.hat
#print Dilation.cosine
#print Dilation.centeredMode
#print Dilation.piece
#print Dilation.Jet
#print Dilation.chain
#print Dilation.far
#print Dilation.rho
#print Dilation.moment
#print Dilation.H
#print Dilation.pencil
#print Dilation.WeakPencil
#print Dilation.StrongPencil
#print Dilation.Residue
#print Dilation.Residue.size
#print Dilation.full
#print Dilation.hit
#print Dilation.Residue.gain
#print Dilation.Residue.after
#print Dilation.cross
#print Dilation.bound
#print Dilation.kron
#print Dilation.auditPivot
#print Dilation.pencilVerdict
#print Dilation.mix
#print Dilation.tilt
#print Dilation.tolerance
#print Dilation.pad
#print Dilation.padLinear
#print Dilation.Pair
#print Dilation.pairLaw
#print Dilation.pairMean
#print Dilation.meanLog
#print Dilation.varLog
#print Dilation.centered
#print Dilation.cubic
#print Dilation.meshTest
#print Dilation.signAt
#print Dilation.toggle
#print Dilation.signed
#print Dilation.stair
#print Dilation.gram
#print Dilation.TwoInt
#print Dilation.wheel
#print Dilation.hLog
#print Dilation.Phi
#print Dilation.axes
#print Dilation.top
#print Dilation.Assign
#print Dilation.Supported
#print Dilation.phase
#print Dilation.Spin
#print Dilation.roll
#print Dilation.toss
#print Dilation.tensor
#print Dilation.a₀
#print Dilation.s₀
#print Dilation.q
#print Dilation.alpha
#print Dilation.damp
#print Dilation.primeBound
#print Dilation.leftCurve
#print Dilation.rightCurve
#print Dilation.leftVal
#print Dilation.rightVal
#print Dilation.high
#print Dilation.nHigh
#print Dilation.splitPair
#print Dilation.tax
#print Dilation.centre
#print Dilation.jointPair
#print Dilation.jointPrice
#print Dilation.keep
#print Dilation.synthC
#print Dilation.testSum
#print Dilation.mixFreq
#print Dilation.J
#print Dilation.density
#print Dilation.scaleJ
#print Dilation.leadJ
#print Dilation.decay
#print Dilation.G
#print Dilation.matchesAt
#print Dilation.squareW
#print Dilation.pairsAt
#print Dilation.allAt
#print Dilation.Block
#print Dilation.Block.energy
#print Dilation.Block.capped
#print Dilation.Block.based
#print Dilation.windowOK
#print Dilation.makeBlock
#print Dilation.logMean
#print Dilation.profit
#print Dilation.shiftBudget
#print Dilation.varBudget
#print Dilation.lossBudget
#print Dilation.modulated
#print Dilation.mainP
#print Dilation.ell
#print Dilation.mainTerm
#print Dilation.C
#print Dilation.uMean
#print Dilation.pLin
#print Dilation.pQuad
#print Dilation.A₁
#print Dilation.A₂
#print Dilation.slope₁
#print Dilation.bend
#print Dilation.firstTerm
#print Dilation.secondTerm
#print Dilation.shift
#print Dilation.dual
#print Dilation.score
#print Dilation.reflected
#print Dilation.mirrorQ
#print Dilation.model
#print Dilation.optimum
#print Dilation.segment
#print Dilation.Idx
#print Dilation.primes
#print Dilation.matrix
#print Dilation.eigen
#print Dilation.edge
#print Dilation.countAt
#print Dilation.warp
#print Dilation.spread
#print Dilation.transPoly
#print Dilation.warpCost
#print Dilation.polyCost
#print Dilation.denomCost
#print Dilation.numerCost
#print Dilation.warpBound
#print Dilation.prices
#print Dilation.trial
#print Dilation.primesTo
#print Dilation.primePi
#print Dilation.PNT
#print Dilation.QuantPNT
#print Dilation.Precision
#print Dilation.U
#print Dilation.jacobianU
#print Dilation.densityRatio
#print Dilation.weight
#print Dilation.primeBand
#print Dilation.heads
#print Dilation.envelope
#print Dilation.Narrow
#print Dilation.major
#print Dilation.band
#print Dilation.logKernel
#print Dilation.mainIntegral
#print Dilation.intError
#print Dilation.xLo
#print Dilation.xHi
#print Dilation.window
#print Dilation.core
#print Dilation.primeMain
#print Dilation.squareCost
#print Dilation.rowCost
#print Dilation.twoRates
#print Dilation.proxy
#print Dilation.height
#print Dilation.slack
#print Dilation.budget
#print Dilation.friable
#print Dilation.scarce
#print Dilation.need
#print Dilation.part
#print Dilation.rest
#print Dilation.smoothSet
#print Dilation.discard
#print Dilation.Attain
#print Dilation.Enclose
#print Dilation.loglog
#print Dilation.T
#print Dilation.Fresh
#print Dilation.replica
#print Dilation.initial
#print Dilation.divWeight
#print Dilation.divGram
#print Dilation.place
#print Dilation.depth
#print Dilation.charge
#print Dilation.Budget
#print Dilation.primeMatrix
#print Dilation.gap
#print Dilation.liftCopies
#print Dilation.cutCost
#print Dilation.zetaBound
#print Dilation.Saving
#print Dilation.supply
#print Dilation.overlap
#print Dilation.packet
#print Dilation.trig
#print Dilation.Envelope
#print Dilation.Synth
#print Dilation.Admissible
#print Dilation.packetTail
#print Dilation.Coordinates
#print Dilation.D
#print Dilation.convD
#print Dilation.Block.pool
#print Dilation.Block.Cells
#print Dilation.Block.rowN
#print Dilation.Block.colM
#print Dilation.Block.label
#print Dilation.Block.amp
#print Dilation.Block.load
#print Dilation.correlation
#print Dilation.Block.height
#print Dilation.Block.period
#print Dilation.Block.period_nonzero
#print Dilation.Block.Code
#print Dilation.Block.Menu
#print Dilation.Block.primary
#print Dilation.Block.mirror
#print Dilation.Block.mirrorLoss
#print Dilation.retreat
#print Dilation.position
#print Dilation.ordered
#print Dilation.levelCount
#print Dilation.cosineCoeff
#print Dilation.IsCosine
#print Dilation.Block.signal
#print Dilation.Block.penalty
#print Dilation.combo
#print Dilation.chunk
#print Dilation.series
#print Dilation.GramBound
#print Dilation.retreatCost
#print Dilation.spanSum
#print Dilation.control
#print Dilation.Block.poly
#print Dilation.Block.scale
#print Dilation.Block.freq
#print Dilation.unitMeasure
#print Dilation.reduce
#print Dilation.repr01
#print Dilation.onLine
#print Dilation.FourierAt
#print Dilation.RealClass
#print Dilation.natural
#print Dilation.Block.drift
#print Dilation.cutD
#print Dilation.Converges
#print Dilation.majorant
#print Dilation.Block.script
#print Dilation.Block.testAmp
#print Dilation.Block.realAmp
#print Dilation.Block.reflection
#print Dilation.L2Limit
#print Dilation.PointLimit
#print Dilation.Both
#print Dilation.LargeNorm
#print Dilation.LargePoint
#print Dilation.cosineSeries
#print Dilation.CosineLimit
#print Dilation.Rule
#print Dilation.Lot
#print Dilation.Lot.actual
#print Dilation.Lot.fee
#print Dilation.Lot.Coherent
#print Dilation.Lot.Compatible
#print Dilation.Lot.Accept
#print Dilation.Lot.Meets
#print Dilation.Feasible
#print Dilation.Ordered
#print Dilation.Cheap
#print Dilation.smallFee
#print Dilation.Entries
#print Dilation.along
#print Dilation.joined
#print Dilation.copyAmp
#print Dilation.UnboundedL2
#print Dilation.UnboundedBoth
#print Dilation.Headroom
#print Dilation.zetaSum
#print Dilation.L2Prices
#print Dilation.PointPrices
#print Dilation.unitProbability
#print Dilation.Paper.ClassicalPNT
#print Dilation.Paper.QuantitativePNT

#check Dilation.RangeOK.pos
#check Dilation.RangeOK.twice
#check Dilation.mass_nonneg
#check Dilation.mass_eq_zero
#check Dilation.form_scale
#check Dilation.mass_scale
#check Dilation.Primes.pos
#check Dilation.Primes.value_pos
#check Dilation.Primes.value_factor
#check Dilation.Primes.value_inj
#check Dilation.Primes.support
#check Dilation.value_order
#check Dilation.digits_val
#check Dilation.value_digits
#check Dilation.Primes.log_value
#check Dilation.Primes.log_factor
#check Dilation.exp_linear_top
#check Dilation.exp_pow_top
#check Dilation.exp_wins
#check Dilation.sqrt_top
#check Dilation.exp_sqrt_wins
#check Dilation.one_over_top
#check Dilation.div_log_top
#check Dilation.tau_pos
#check Dilation.tau_grows
#check Dilation.tau_top
#check Dilation.priceRate_pos
#check Dilation.priceRate_mono
#check Dilation.priceRate_scale
#check Dilation.exp_compare
#check Dilation.small_exp
#check Dilation.independent
#check Dilation.mean_single
#check Dilation.mean_off
#check Dilation.mean_square
#check Dilation.variance_le
#check Dilation.level_cut
#check Dilation.layer_height
#check Dilation.slice_integral
#check Dilation.abs_pair
#check Dilation.abs_prod
#check Dilation.Quad.nn
#check Dilation.Quad.congr
#check Dilation.Quad.const
#check Dilation.Quad.linear
#check Dilation.Quad.add
#check Dilation.Quad.poly
#check Dilation.Quad.mul
#check Dilation.origin_ray
#check Dilation.gain_origin
#check Dilation.cost_nn
#check Dilation.cost_le
#check Dilation.step_nn
#check Dilation.step_le
#check Dilation.step_sq_le
#check Dilation.gain_le_two
#check Dilation.gain_le_inv
#check Dilation.gain_scale
#check Dilation.gain_bound
#check Dilation.vec_ae
#check Dilation.vec_id
#check Dilation.vec_inner
#check Dilation.vec_norm
#check Dilation.vec_add
#check Dilation.vec_sub
#check Dilation.vec_mul
#check Dilation.vec_sum
#check Dilation.preserves
#check Dilation.Square.dilate
#check Dilation.vec_dilate
#check Dilation.power_dilate
#check Dilation.le_cap
#check Dilation.cap_le
#check Dilation.cap_nn
#check Dilation.exists_gt_cap
#check Dilation.le_F
#check Dilation.F_le
#check Dilation.F_nn
#check Dilation.cap_le_F
#check Dilation.F_le_two
#check Dilation.F_le_inv
#check Dilation.F_anti
#check Dilation.F_convex
#check Dilation.F_cont
#check Dilation.F_at
#check Dilation.F_ge_trial
#check Dilation.F_large
#check Dilation.F_small
#check Dilation.F_pos
#check Dilation.continuous_li_density
#check Dilation.interval_li
#check Dilation.Li_pos
#check Dilation.Li_deriv
#check Dilation.div_log_deriv
#check Dilation.eventual_deriv_lower
#check Dilation.Li_relative
#check Dilation.exp_cubic
#check Dilation.log_quad
#check Dilation.log_linear
#check Dilation.Quad.change
#check Dilation.Quad.from_zero
#check Dilation.Quad.exponential
#check Dilation.Quad.logarithm
#check Dilation.Quad.scale
#check Dilation.Quad.diff
#check Dilation.Quad.motion
#check Dilation.int_cont
#check Dilation.sq_cont
#check Dilation.eChar_norm
#check Dilation.eChar_dilate
#check Dilation.eChar_orth
#check Dilation.eChar_int
#check Dilation.tone_cont
#check Dilation.tone_complex
#check Dilation.tone_dilate
#check Dilation.hat_int
#check Dilation.hat_neg
#check Dilation.tone_hat
#check Dilation.hat_inner
#check Dilation.tone_inner
#check Dilation.tone_power
#check Dilation.cosine_cont
#check Dilation.cosine_int
#check Dilation.cosine_product
#check Dilation.cosine_dot
#check Dilation.mode_cont
#check Dilation.centeredMode_ne
#check Dilation.mode_bound
#check Dilation.piece_nn
#check Dilation.slide
#check Dilation.piece_mass
#check Dilation.piece_step
#check Dilation.piece_cost
#check Dilation.band_replicas
#check Dilation.cap_cut
#check Dilation.Jet.congr
#check Dilation.Jet.const
#check Dilation.Jet.coord
#check Dilation.Jet.add
#check Dilation.Jet.scale
#check Dilation.Jet.mul
#check Dilation.Jet.scaled_exp
#check Dilation.Jet.exponential
#check Dilation.chain_symm
#check Dilation.chain_diag
#check Dilation.chain_nn
#check Dilation.far_nn
#check Dilation.geo_subsum
#check Dilation.far_row
#check Dilation.far_col
#check Dilation.form_nn
#check Dilation.form_le
#check Dilation.form_add
#check Dilation.form_flip
#check Dilation.chain_split
#check Dilation.chain_second
#check Dilation.moment_zero
#check Dilation.rho_pos
#check Dilation.rho_cont
#check Dilation.rho_left
#check Dilation.rho_right
#check Dilation.rho_integrable
#check Dilation.H_left
#check Dilation.H_right
#check Dilation.H_pos
#check Dilation.pencil_F
#check Dilation.F_pencil
#check Dilation.pencil_first
#check Dilation.StrongPencil.pos
#check Dilation.mass_tail
#check Dilation.pencil_tail
#check Dilation.pivot_forward
#check Dilation.pivot_backward
#check Dilation.pivot_safe
#check Dilation.hit_cont
#check Dilation.hit_nn
#check Dilation.hit_cap
#check Dilation.hit_zero
#check Dilation.hit_minor
#check Dilation.Residue.size_pos
#check Dilation.Residue.size_le
#check Dilation.Residue.gain_le
#check Dilation.Residue.after_size
#check Dilation.Residue.gain_law
#check Dilation.cross_comm
#check Dilation.cross_expand
#check Dilation.cross_psd
#check Dilation.kron_eq
#check Dilation.bound_kron
#check Dilation.audit_start
#check Dilation.audit_next
#check Dilation.pivot_cast
#check Dilation.auditPivot_sound
#check Dilation.audit_F
#check Dilation.power_exp
#check Dilation.rho_power_le
#check Dilation.radius
#check Dilation.moment_majorant
#check Dilation.moment_integrable
#check Dilation.moment_deriv
#check Dilation.H_deriv
#check Dilation.rays_compact
#check Dilation.cap_attained
#check Dilation.mix_sq
#check Dilation.mix_ray
#check Dilation.mix_cost
#check Dilation.mix_step
#check Dilation.Ray.chain_bounds
#check Dilation.Ray.chain_first
#check Dilation.Ray.chain_log
#check Dilation.Ray.weighted
#check Dilation.Ray.tilted_upper
#check Dilation.form_abs
#check Dilation.chain_upper
#check Dilation.mean_int
#check Dilation.mean_gain
#check Dilation.tolerance_pos
#check Dilation.select_choice
#check Dilation.pad_apply
#check Dilation.pad_out
#check Dilation.pad_sum
#check Dilation.pad_mass
#check Dilation.pad_form
#check Dilation.bound_pullback
#check Dilation.pad_tilt
#check Dilation.Ray.pair
#check Dilation.pairMean_swap
#check Dilation.law_shift
#check Dilation.pairMean_gap
#check Dilation.meanLog_deriv
#check Dilation.centered_identity
#check Dilation.centered_int
#check Dilation.centered_value
#check Dilation.layer_comparison
#check Dilation.layer_variance
#check Dilation.curvature
#check Dilation.meshTable
#check Dilation.meshBounds
#check Dilation.meshUpper
#check Dilation.chord_F
#check Dilation.gap_cubic
#check Dilation.sign_sq
#check Dilation.sign_toggle
#check Dilation.sign_same
#check Dilation.signed_toggle
#check Dilation.toggle_mean
#check Dilation.sign_moments
#check Dilation.stair_norm
#check Dilation.stair_cross
#check Dilation.chain_gram
#check Dilation.stair_ne
#check Dilation.stair_support
#check Dilation.TwoInt.add
#check Dilation.TwoInt.scale
#check Dilation.half_integral
#check Dilation.exp_left
#check Dilation.exp_right
#check Dilation.wheel_inj
#check Dilation.wheel_norm
#check Dilation.wheel_zero
#check Dilation.wheel_add
#check Dilation.unit_conj
#check Dilation.orth_shift
#check Dilation.wheel_pow
#check Dilation.wheel_orth
#check Dilation.hLog_deriv
#check Dilation.hLog_deriv₂
#check Dilation.mulH_deriv
#check Dilation.layer_deriv
#check Dilation.layer_increasing
#check Dilation.layer_convex
#check Dilation.hLog_convex
#check Dilation.Phi_deriv
#check Dilation.Phi_strict
#check Dilation.form_dot
#check Dilation.form_diag
#check Dilation.axes_mul
#check Dilation.mul_axes
#check Dilation.diag_form
#check Dilation.mass_axes
#check Dilation.mass_from
#check Dilation.form_from
#check Dilation.eigenvector_test
#check Dilation.top_ge
#check Dilation.top_attained
#check Dilation.top_bound
#check Dilation.bound_top
#check Dilation.mass_pos
#check Dilation.cubic_upper
#check Dilation.cubic_lower
#check Dilation.cubic_enclosure
#check Dilation.inverse_trial
#check Dilation.Supported.mul
#check Dilation.Supported.divisor
#check Dilation.Supported.out
#check Dilation.phase_norm
#check Dilation.phase_one
#check Dilation.phase_mul
#check Dilation.phase_add
#check Dilation.phase_at
#check Dilation.phase_distinct
#check Dilation.phase_orth
#check Dilation.real_average
#check Dilation.conj_average
#check Dilation.spin_zero
#check Dilation.spin_mod
#check Dilation.spin_two
#check Dilation.spin_four
#check Dilation.roll_eq
#check Dilation.roll_cont
#check Dilation.toss_cont
#check Dilation.toss_second
#check Dilation.toss_fourth
#check Dilation.roll_integral
#check Dilation.toss_sq
#check Dilation.toss_energy
#check Dilation.toss_energy_fourth
#check Dilation.toss_weighted
#check Dilation.gram_sum
#check Dilation.gram_psd
#check Dilation.gram_symm
#check Dilation.tensor_gram
#check Dilation.bound_transport
#check Dilation.bound_tensor
#check Dilation.half_in
#check Dilation.Phi_left
#check Dilation.Phi_right
#check Dilation.unique_crossing
#check Dilation.a₀_mem
#check Dilation.Phi_zero
#check Dilation.s₀_range
#check Dilation.RangeOK.q_pos
#check Dilation.RangeOK.q_lb
#check Dilation.RangeOK.q_ub
#check Dilation.RangeOK.a_mem
#check Dilation.RangeOK.a_pos
#check Dilation.RangeOK.sq_eq
#check Dilation.RangeOK.sa_eq
#check Dilation.q_eq
#check Dilation.alpha_anti
#check Dilation.alpha_s₀
#check Dilation.Phi_sign_lt
#check Dilation.Phi_sign_gt
#check Dilation.form_damp
#check Dilation.damp_gram
#check Dilation.primeBound_nn
#check Dilation.bound_damped
#check Dilation.tensor_chain
#check Dilation.left_values
#check Dilation.right_values
#check Dilation.left_point
#check Dilation.right_point
#check Dilation.H_enclosure
#check Dilation.moment_enclosure
#check Dilation.vanish_some
#check Dilation.below_high
#check Dilation.minmax_lower
#check Dilation.minmax_upper
#check Dilation.pair_variance
#check Dilation.price_pos
#check Dilation.keep_pair
#check Dilation.two_tails
#check Dilation.pair_projection
#check Dilation.mass_joint
#check Dilation.mass_keep
#check Dilation.centre_gap
#check Dilation.log_price
#check Dilation.synthC_expand
#check Dilation.point_mean
#check Dilation.integral_mean
#check Dilation.centered_power
#check Dilation.weighted_scatter
#check Dilation.toss_select
#check Dilation.centered_sum
#check Dilation.spectrum_scatter
#check Dilation.cosine_square
#check Dilation.cosine_cost
#check Dilation.transform
#check Dilation.H_integral
#check Dilation.density_scale
#check Dilation.change_density
#check Dilation.density_value
#check Dilation.J_eq
#check Dilation.decay_pos
#check Dilation.decay_lt_one
#check Dilation.decay_eq
#check Dilation.decay_mul
#check Dilation.decay_anti
#check Dilation.G_eq
#check Dilation.G_symm
#check Dilation.G_diag
#check Dilation.G_pos
#check Dilation.exp_dist
#check Dilation.Primes.kernel
#check Dilation.Primes.damping
#check Dilation.two_roots
#check Dilation.pairs_kernel
#check Dilation.tensor_test
#check Dilation.swapped_test
#check Dilation.fourth_paired
#check Dilation.Block.pos
#check Dilation.Block.energy_nn
#check Dilation.pad_keep
#check Dilation.makeBlock_capped
#check Dilation.makeBlock_based
#check Dilation.makeBlock_eq
#check Dilation.block_retention
#check Dilation.block_profit
#check Dilation.bound_embed
#check Dilation.Primes.compress
#check Dilation.Primes.uniform
#check Dilation.modulation_mean
#check Dilation.joint_orth
#check Dilation.modulation_mul
#check Dilation.main_cont
#check Dilation.main_second
#check Dilation.main_squared
#check Dilation.main_fourth
#check Dilation.main_fourth_le
#check Dilation.scaleJ_pos
#check Dilation.leadJ_pos
#check Dilation.C_pos
#check Dilation.J_positive
#check Dilation.q_ell
#check Dilation.stationarity
#check Dilation.cstar_formula
#check Dilation.leadJ_add
#check Dilation.strict_main
#check Dilation.C_inf
#check Dilation.discrete_integral
#check Dilation.head_decay
#check Dilation.tail_decay
#check Dilation.exp_for_left
#check Dilation.exp_for_right
#check Dilation.sign_at_left
#check Dilation.sign_at_right
#check Dilation.crossing_bracket
#check Dilation.special_fourth
#check Dilation.edge_bracket
#check Dilation.leadJ_deriv
#check Dilation.A₁_deriv
#check Dilation.bend_pos
#check Dilation.bend_eq
#check Dilation.uMean_eq
#check Dilation.firstTerm_eq
#check Dilation.firstTerm_neg
#check Dilation.firstTerm_pos
#check Dilation.firstTerm_zero
#check Dilation.second_at_zero
#check Dilation.secondTerm_pos
#check Dilation.gram_triangular
#check Dilation.Primes.positive
#check Dilation.score_eq
#check Dilation.score_le
#check Dilation.dual_eq
#check Dilation.dual_cont
#check Dilation.logMean_nn
#check Dilation.logMean_le
#check Dilation.balance
#check Dilation.dual_min
#check Dilation.mirror_unique
#check Dilation.reflected_product
#check Dilation.mirror_cont
#check Dilation.mirror_exact
#check Dilation.budget_duality
#check Dilation.dual_block
#check Dilation.leadJ_jet
#check Dilation.main_jet
#check Dilation.mean_jet
#check Dilation.A₁_jet
#check Dilation.A₂_jet
#check Dilation.square_shift
#check Dilation.model_expansion
#check Dilation.mem_segment
#check Dilation.card_segment
#check Dilation.seg_nonempty
#check Dilation.idx_pos
#check Dilation.idx_le
#check Dilation.mem_primes
#check Dilation.primes_ok
#check Dilation.factors_le
#check Dilation.matrix_symm
#check Dilation.definite
#check Dilation.eigen_pos
#check Dilation.edge_pos
#check Dilation.eigen_count
#check Dilation.matrix_bound
#check Dilation.edge_le
#check Dilation.nat_upper
#check Dilation.warp_quad
#check Dilation.trans_quad
#check Dilation.spread_quad
#check Dilation.numer_quad
#check Dilation.warp_error
#check Dilation.centre_price
#check Dilation.model_cont
#check Dilation.optimum_cont
#check Dilation.model_zero
#check Dilation.optimum_zero
#check Dilation.cubic_absorb
#check Dilation.model_min
#check Dilation.Li_bounds
#check Dilation.PNT.relative
#check Dilation.PNT.precision
#check Dilation.QuantPNT.precision
#check Dilation.U_deriv
#check Dilation.jacobianU_ge
#check Dilation.U_left
#check Dilation.U_right
#check Dilation.U_mag
#check Dilation.transPoly_eq
#check Dilation.spread_eq
#check Dilation.warpBound_nn
#check Dilation.densityRatio_bound
#check Dilation.density_cont
#check Dilation.density_pos
#check Dilation.density_anti
#check Dilation.density_first
#check Dilation.density_second
#check Dilation.density_polynomial
#check Dilation.weight_value
#check Dilation.mem_to
#check Dilation.primesTo_ok
#check Dilation.band_ok
#check Dilation.mem_band
#check Dilation.primeBand_card
#check Dilation.heads_integral
#check Dilation.heads_value
#check Dilation.slice_value
#check Dilation.envelope_nn
#check Dilation.envelope_cont
#check Dilation.envelope_integrable
#check Dilation.density_envelope
#check Dilation.weight_bound
#check Dilation.prime_abel
#check Dilation.major_nn
#check Dilation.tail_weight
#check Dilation.outside_integral
#check Dilation.Narrow.in_band
#check Dilation.Narrow.band_pos
#check Dilation.Narrow.endpoint
#check Dilation.warped_band
#check Dilation.weight_tail_bound
#check Dilation.transfer_error
#check Dilation.shift_positive
#check Dilation.logKernel_cont
#check Dilation.logKernel_eq
#check Dilation.intError_nn
#check Dilation.integral_cubic
#check Dilation.xLo_pos
#check Dilation.xHi_pos
#check Dilation.Narrow.gap
#check Dilation.Narrow.xLo_top
#check Dilation.Narrow.xHi_top
#check Dilation.Narrow.loHi
#check Dilation.window_ok
#check Dilation.mem_window
#check Dilation.core_nn
#check Dilation.core_le
#check Dilation.core_tail
#check Dilation.core_anti
#check Dilation.decay_cont
#check Dilation.core_cont
#check Dilation.squareCost_pos
#check Dilation.rowCost_pos
#check Dilation.prime_one
#check Dilation.prime_denom
#check Dilation.decay_sq
#check Dilation.Primes.squares
#check Dilation.Primes.loss
#check Dilation.Primes.row_cost
#check Dilation.Primes.core_head
#check Dilation.Primes.core_far
#check Dilation.core_scaled
#check Dilation.core_integral
#check Dilation.boundary_cost
#check Dilation.small_primes
#check Dilation.far_comparison
#check Dilation.far_primes
#check Dilation.core_near
#check Dilation.upper_primes
#check Dilation.Precision.window
#check Dilation.mainIntegral_bound
#check Dilation.prime_compare
#check Dilation.proxy_estimate
#check Dilation.finite_geo
#check Dilation.Primes.box_sum
#check Dilation.Primes.rankin
#check Dilation.height_low
#check Dilation.height_high
#check Dilation.window_log
#check Dilation.window_card
#check Dilation.window_decay
#check Dilation.shift_small
#check Dilation.variance_rate
#check Dilation.variance_small
#check Dilation.retention_rate
#check Dilation.choose_narrow
#check Dilation.rankin_cost
#check Dilation.sparse_bound
#check Dilation.Block.window_friable
#check Dilation.Block.sparse
#check Dilation.cap_error
#check Dilation.slack_small
#check Dilation.need_ge
#check Dilation.outside_factors
#check Dilation.Primes.part_pos
#check Dilation.Primes.part_based
#check Dilation.Primes.part_dvd
#check Dilation.Primes.split_eq
#check Dilation.Primes.log_part
#check Dilation.Primes.split_log
#check Dilation.discard_le
#check Dilation.Precision.zero
#check Dilation.cube_vanish
#check Dilation.inv_vanish
#check Dilation.model_tends
#check Dilation.optimum_tends
#check Dilation.proxy_tends
#check Dilation.need_tends
#check Dilation.need_gap
#check Dilation.prices_interval
#check Dilation.Attain.weaken
#check Dilation.gap_enough
#check Dilation.finite_lower
#check Dilation.finite_upper
#check Dilation.Attain.edge
#check Dilation.Enclose.edge_error
#check Dilation.sandwich
#check Dilation.leading_window
#check Dilation.sharp_window
#check Dilation.loglog_pos
#check Dilation.exp_loglog
#check Dilation.T_eq
#check Dilation.T_pos
#check Dilation.log_nat_top
#check Dilation.loglog_top
#check Dilation.T_top
#check Dilation.tenth
#check Dilation.edge_limit
#check Dilation.edge_precision
#check Dilation.edge_expansion
#check Dilation.G_self
#check Dilation.fresh_window
#check Dilation.Fresh.inj
#check Dilation.Fresh.kernel
#check Dilation.initial_prime
#check Dilation.initial_sub
#check Dilation.discard_estimate
#check Dilation.rates_cost
#check Dilation.count_cut
#check Dilation.divWeight_nn
#check Dilation.divWeight_diag
#check Dilation.divWeight_rpow
#check Dilation.divWeight_mul
#check Dilation.gcd_log
#check Dilation.G_lcm
#check Dilation.divWeight_product
#check Dilation.divGram_nn
#check Dilation.divGram_lower
#check Dilation.place_top
#check Dilation.exp_place
#check Dilation.tau_add
#check Dilation.offset_ratio
#check Dilation.tau_ratio
#check Dilation.T_ratio
#check Dilation.depth_pos
#check Dilation.depth_eq
#check Dilation.depth_lt
#check Dilation.charge_nn
#check Dilation.charge_mono
#check Dilation.tau_mono
#check Dilation.T_upper
#check Dilation.T_fraction
#check Dilation.primeMatrix_value
#check Dilation.primeMatrix_form
#check Dilation.gap_pos
#check Dilation.primeMatrix_bound
#check Dilation.lift_mass
#check Dilation.Fresh.replicaForm
#check Dilation.Fresh.replicaPos
#check Dilation.Block.mass_pos
#check Dilation.lifted_count
#check Dilation.cutCost_limit
#check Dilation.cutCost_eq
#check Dilation.count_upper
#check Dilation.zetaBound_pos
#check Dilation.decay_total
#check Dilation.divWeight_total
#check Dilation.divGram_upper
#check Dilation.divGram_gap
#check Dilation.strict_saving
#check Dilation.critical_saving
#check Dilation.price_gap
#check Dilation.two_power_top
#check Dilation.dyadic_price
#check Dilation.Budget.dyadic
#check Dilation.supply_ok
#check Dilation.mem_supply
#check Dilation.supply_log
#check Dilation.many_primes
#check Dilation.supply_size
#check Dilation.supply_far
#check Dilation.fresh_supply
#check Dilation.replica_log
#check Dilation.count_replica
#check Dilation.count_lower
#check Dilation.overlap_upper
#check Dilation.lcm_index
#check Dilation.overlap_lower
#check Dilation.packet_cont
#check Dilation.trig_sq
#check Dilation.packet_vec
#check Dilation.packet_power
#check Dilation.packet_le
#check Dilation.trig_diff
#check Dilation.packetTail_zero
#check Dilation.Envelope.synth
#check Dilation.Synth.error
#check Dilation.D_apply
#check Dilation.divisor_formula
#check Dilation.convD_eq
#check Dilation.D_real
#check Dilation.D_abs
#check Dilation.gram_apply_le
#check Dilation.D_upper
#check Dilation.divGram_apply
#check Dilation.D_block
#check Dilation.Block.pool_one
#check Dilation.Block.pool_cases
#check Dilation.Block.pool_pos
#check Dilation.Block.support
#check Dilation.Block.modes_supported
#check Dilation.Block.pool_ratio
#check Dilation.Block.amp_nn
#check Dilation.Block.label_supported
#check Dilation.Block.cell_inj
#check Dilation.Block.cell_mass
#check Dilation.Block.load_eq
#check Dilation.Block.energy_le_load
#check Dilation.missed_pair
#check Dilation.Block.le_edge
#check Dilation.buffer_block
#check Dilation.D_one
#check Dilation.count_bounds
#check Dilation.count_positive
#check Dilation.count_limit
#check Dilation.hat_ae
#check Dilation.hat_ext
#check Dilation.trig_hat
#check Dilation.Synth.hat_nat
#check Dilation.Synth.admissible
#check Dilation.Admissible.series
#check Dilation.packet_dilate
#check Dilation.trig_corr
#check Dilation.Synth.corr
#check Dilation.trig_bound
#check Dilation.gram_bound
#check Dilation.Block.height_pos
#check Dilation.Block.row_le
#check Dilation.Block.col_le
#check Dilation.Block.label_le
#check Dilation.Block.pair_le
#check Dilation.Block.single_le
#check Dilation.Block.mirror_le
#check Dilation.Block.primary_cont
#check Dilation.Block.mirror_continuous
#check Dilation.Block.primary_second
#check Dilation.Block.primary_fourth
#check Dilation.Block.mirror_small
#check Dilation.retreat_top
#check Dilation.retreat_bounds
#check Dilation.retreat_gap
#check Dilation.tau_retreat
#check Dilation.coarse_edge
#check Dilation.retreat_budget
#check Dilation.size_idx
#check Dilation.eigen_ordered
#check Dilation.ordered_decreasing
#check Dilation.ordered_positive
#check Dilation.matrix_definite
#check Dilation.ordered_charpoly
#check Dilation.ordered_top
#check Dilation.levelCount_eq
#check Dilation.count_power
#check Dilation.standard_pi
#check Dilation.cosine_envelope
#check Dilation.cosine_formula
#check Dilation.cosine_exists
#check Dilation.IsCosine.admissible
#check Dilation.cosine_trig
#check Dilation.IsCosine.corr_lower
#check Dilation.Block.signal_cont
#check Dilation.Block.signal_second
#check Dilation.Block.signal_weight
#check Dilation.Block.signal_fourth
#check Dilation.Block.penalty_nn
#check Dilation.Block.phase_choice
#check Dilation.D_log_upper
#check Dilation.D_log_lower
#check Dilation.D_lower_level
#check Dilation.divisor_limit
#check Dilation.combo_sq
#check Dilation.combo_vec
#check Dilation.combo_power
#check Dilation.Block.cosine_power
#check Dilation.GramBound.test
#check Dilation.chunk_eq
#check Dilation.chunk_sq
#check Dilation.series_sq
#check Dilation.GramBound.chunks
#check Dilation.opt_bound
#check Dilation.retreat_inverse
#check Dilation.retreat_optimum
#check Dilation.retreat_stable
#check Dilation.control_start
#check Dilation.control_next
#check Dilation.prefix_split
#check Dilation.prefix_le
#check Dilation.control_nn
#check Dilation.prefix_set
#check Dilation.prefix_sq
#check Dilation.control_sq
#check Dilation.vec_abs
#check Dilation.power_max
#check Dilation.Block.combo_cont
#check Dilation.Block.poly_cont
#check Dilation.Block.poly_expand
#check Dilation.Block.sum_coeff
#check Dilation.Block.poly_mass
#check Dilation.Block.poly_scatter
#check Dilation.D_lower_cubic
#check Dilation.divisor_expansion
#check Dilation.cross_inj
#check Dilation.disjoint_power
#check Dilation.isolated_packet
#check Dilation.isolated_le
#check Dilation.unit_restrict
#check Dilation.reduce_preserving
#check Dilation.reduce_repr
#check Dilation.repr_reduce
#check Dilation.repr_preserving
#check Dilation.int_line
#check Dilation.line_hat
#check Dilation.line_periodic
#check Dilation.decay_integer
#check Dilation.line_class
#check Dilation.RealClass.lift
#check Dilation.natural_eq
#check Dilation.Block.crude
#check Dilation.Block.drift_sq
#check Dilation.Block.drift_power
#check Dilation.Block.poly_large
#check Dilation.prefix_mono
#check Dilation.GramBound.maximal
#check Dilation.combo_tendsto
#check Dilation.packet_remove
#check Dilation.outside_bound
#check Dilation.cutD_pos
#check Dilation.cutD_size
#check Dilation.choose_scales
#check Dilation.copy_tail
#check Dilation.copy_card
#check Dilation.dyadic_limit
#check Dilation.ae_subsequence
#check Dilation.ae_sum_of_vec
#check Dilation.majorant_bound
#check Dilation.global_convergence
#check Dilation.real_pair
#check Dilation.Block.script_norm
#check Dilation.Block.script_one
#check Dilation.Block.test_mass
#check Dilation.Block.real_mass
#check Dilation.Block.script_pair
#check Dilation.Block.script_sum
#check Dilation.power_pair
#check Dilation.power_div
#check Dilation.Block.reflection_cont
#check Dilation.Block.reflection_bound
#check Dilation.Block.fit_identity
#check Dilation.Block.completion_loss
#check Dilation.residue_decay
#check Dilation.infinite_hits
#check Dilation.ae_vanish
#check Dilation.mean_square_line
#check Dilation.onLine_limit
#check Dilation.Converges.line
#check Dilation.cosineSeries_eq
#check Dilation.IsCosine.line
#check Dilation.control_summable
#check Dilation.universal_strict
#check Dilation.universal_critical
#check Dilation.Lot.pos
#check Dilation.Ordered.sep
#check Dilation.Ordered.unique
#check Dilation.Cheap.fee
#check Dilation.Cheap.of_log
#check Dilation.finite_ceiling
#check Dilation.finite_price
#check Dilation.Ordered.complete
#check Dilation.smallFee_pos
#check Dilation.Ordered.realization
#check Dilation.copy_room
#check Dilation.copy_price
#check Dilation.copy_high
#check Dilation.Ordered.inj
#check Dilation.Ordered.join
#check Dilation.Ordered.gaps
#check Dilation.Ordered.bill
#check Dilation.Lot.fee_mono
#check Dilation.Ordered.budget
#check Dilation.segment_eq_Ioc
#check Dilation.series_sub
#check Dilation.Ordered.diff
#check Dilation.Ordered.norm_diff
#check Dilation.phase_lot
#check Dilation.copy_mass
#check Dilation.copy_combo
#check Dilation.copy_drift
#check Dilation.Synth.unique
#check Dilation.combo_same
#check Dilation.Fresh.replica_pos
#check Dilation.cosine_lot
#check Dilation.eventual_correction
#check Dilation.phase_price
#check Dilation.little_norm
#check Dilation.actual_hits
#check Dilation.Ordered.unbounded
#check Dilation.concatenate
#check Dilation.generations
#check Dilation.headroom_limits
#check Dilation.cosine_feasible
#check Dilation.simultaneous_cosine
#check Dilation.adaptive_feasible
#check Dilation.adaptive_critical
#check Dilation.Budget.absolute
#check Dilation.majorized_series
#check Dilation.cosine_comparison
#check Dilation.cosine_critical
#check Dilation.line_norm
#check Dilation.UnboundedL2.line
#check Dilation.UnboundedBoth.line
#check Dilation.cosine_lift
#check Dilation.same_cosine
#check Dilation.zeta_piece
#check Dilation.zeta_converges
#check Dilation.multiples
#check Dilation.divisor_gram_exact
#check Dilation.overlap_exact
#check Dilation.overlap_limit
#check Dilation.IsCosine.corr_exact
#check Dilation.line_correlation
#check Dilation.cosine_gram_exact
#check Dilation.gram_exact_bound
#check Dilation.theoremTwoA
#check Dilation.theoremTwoB
#check Dilation.critical_positive
#check Dilation.critical_negative
#check Dilation.cosine_real
#check Dilation.LargeNorm.excludes
#check Dilation.LargePoint.excludes
#check Dilation.inf_criterion
#check Dilation.critical_infima
#check Dilation.Paper.prime_input
#check Dilation.Paper.quantitative_input
#check Dilation.Paper.range_convention
#check Dilation.Paper.scale_convention
#check Dilation.Paper.entry
#check Dilation.Paper.ray_convention
#check Dilation.Paper.sharp_constant
#check Dilation.Paper.class_convention
#check Dilation.Paper.budget_convention
#check Dilation.Paper.natural_order
#check Dilation.Paper.theorem_one_a
#check Dilation.Paper.theorem_one_b
#check Dilation.Paper.theorem_two_a
#check Dilation.Paper.theorem_two_b
#check Dilation.Paper.theorem_two_infima
#check Dilation.Paper.crossing_formula
#check Dilation.Paper.theorem_three_a
#check Dilation.Paper.correction
#check Dilation.Paper.correction_signs
#check Dilation.Paper.theorem_three_b
#check Dilation.Paper.theorem_three_c_below
#check Dilation.Paper.theorem_three_c_above
#check Dilation.Paper.corollary_one
#check Dilation.Paper.corollary_one_precise
#check Dilation.Paper.coefficient_integrals
#check Dilation.Paper.quantitative_implies_classical

#print axioms Dilation.RangeOK.pos
#print axioms Dilation.RangeOK.twice
#print axioms Dilation.mass_nonneg
#print axioms Dilation.mass_eq_zero
#print axioms Dilation.form_scale
#print axioms Dilation.mass_scale
#print axioms Dilation.Primes.pos
#print axioms Dilation.Primes.value_pos
#print axioms Dilation.Primes.value_factor
#print axioms Dilation.Primes.value_inj
#print axioms Dilation.Primes.support
#print axioms Dilation.value_order
#print axioms Dilation.digits_val
#print axioms Dilation.value_digits
#print axioms Dilation.Primes.log_value
#print axioms Dilation.Primes.log_factor
#print axioms Dilation.exp_linear_top
#print axioms Dilation.exp_pow_top
#print axioms Dilation.exp_wins
#print axioms Dilation.sqrt_top
#print axioms Dilation.exp_sqrt_wins
#print axioms Dilation.one_over_top
#print axioms Dilation.div_log_top
#print axioms Dilation.tau_pos
#print axioms Dilation.tau_grows
#print axioms Dilation.tau_top
#print axioms Dilation.priceRate_pos
#print axioms Dilation.priceRate_mono
#print axioms Dilation.priceRate_scale
#print axioms Dilation.exp_compare
#print axioms Dilation.small_exp
#print axioms Dilation.independent
#print axioms Dilation.mean_single
#print axioms Dilation.mean_off
#print axioms Dilation.mean_square
#print axioms Dilation.variance_le
#print axioms Dilation.level_cut
#print axioms Dilation.layer_height
#print axioms Dilation.slice_integral
#print axioms Dilation.abs_pair
#print axioms Dilation.abs_prod
#print axioms Dilation.Quad.nn
#print axioms Dilation.Quad.congr
#print axioms Dilation.Quad.const
#print axioms Dilation.Quad.linear
#print axioms Dilation.Quad.add
#print axioms Dilation.Quad.poly
#print axioms Dilation.Quad.mul
#print axioms Dilation.origin_ray
#print axioms Dilation.gain_origin
#print axioms Dilation.cost_nn
#print axioms Dilation.cost_le
#print axioms Dilation.step_nn
#print axioms Dilation.step_le
#print axioms Dilation.step_sq_le
#print axioms Dilation.gain_le_two
#print axioms Dilation.gain_le_inv
#print axioms Dilation.gain_scale
#print axioms Dilation.gain_bound
#print axioms Dilation.vec_ae
#print axioms Dilation.vec_id
#print axioms Dilation.vec_inner
#print axioms Dilation.vec_norm
#print axioms Dilation.vec_add
#print axioms Dilation.vec_sub
#print axioms Dilation.vec_mul
#print axioms Dilation.vec_sum
#print axioms Dilation.preserves
#print axioms Dilation.Square.dilate
#print axioms Dilation.vec_dilate
#print axioms Dilation.power_dilate
#print axioms Dilation.le_cap
#print axioms Dilation.cap_le
#print axioms Dilation.cap_nn
#print axioms Dilation.exists_gt_cap
#print axioms Dilation.le_F
#print axioms Dilation.F_le
#print axioms Dilation.F_nn
#print axioms Dilation.cap_le_F
#print axioms Dilation.F_le_two
#print axioms Dilation.F_le_inv
#print axioms Dilation.F_anti
#print axioms Dilation.F_convex
#print axioms Dilation.F_cont
#print axioms Dilation.F_at
#print axioms Dilation.F_ge_trial
#print axioms Dilation.F_large
#print axioms Dilation.F_small
#print axioms Dilation.F_pos
#print axioms Dilation.continuous_li_density
#print axioms Dilation.interval_li
#print axioms Dilation.Li_pos
#print axioms Dilation.Li_deriv
#print axioms Dilation.div_log_deriv
#print axioms Dilation.eventual_deriv_lower
#print axioms Dilation.Li_relative
#print axioms Dilation.exp_cubic
#print axioms Dilation.log_quad
#print axioms Dilation.log_linear
#print axioms Dilation.Quad.change
#print axioms Dilation.Quad.from_zero
#print axioms Dilation.Quad.exponential
#print axioms Dilation.Quad.logarithm
#print axioms Dilation.Quad.scale
#print axioms Dilation.Quad.diff
#print axioms Dilation.Quad.motion
#print axioms Dilation.int_cont
#print axioms Dilation.sq_cont
#print axioms Dilation.eChar_norm
#print axioms Dilation.eChar_dilate
#print axioms Dilation.eChar_orth
#print axioms Dilation.eChar_int
#print axioms Dilation.tone_cont
#print axioms Dilation.tone_complex
#print axioms Dilation.tone_dilate
#print axioms Dilation.hat_int
#print axioms Dilation.hat_neg
#print axioms Dilation.tone_hat
#print axioms Dilation.hat_inner
#print axioms Dilation.tone_inner
#print axioms Dilation.tone_power
#print axioms Dilation.cosine_cont
#print axioms Dilation.cosine_int
#print axioms Dilation.cosine_product
#print axioms Dilation.cosine_dot
#print axioms Dilation.mode_cont
#print axioms Dilation.centeredMode_ne
#print axioms Dilation.mode_bound
#print axioms Dilation.piece_nn
#print axioms Dilation.slide
#print axioms Dilation.piece_mass
#print axioms Dilation.piece_step
#print axioms Dilation.piece_cost
#print axioms Dilation.band_replicas
#print axioms Dilation.cap_cut
#print axioms Dilation.Jet.congr
#print axioms Dilation.Jet.const
#print axioms Dilation.Jet.coord
#print axioms Dilation.Jet.add
#print axioms Dilation.Jet.scale
#print axioms Dilation.Jet.mul
#print axioms Dilation.Jet.scaled_exp
#print axioms Dilation.Jet.exponential
#print axioms Dilation.chain_symm
#print axioms Dilation.chain_diag
#print axioms Dilation.chain_nn
#print axioms Dilation.far_nn
#print axioms Dilation.geo_subsum
#print axioms Dilation.far_row
#print axioms Dilation.far_col
#print axioms Dilation.form_nn
#print axioms Dilation.form_le
#print axioms Dilation.form_add
#print axioms Dilation.form_flip
#print axioms Dilation.chain_split
#print axioms Dilation.chain_second
#print axioms Dilation.moment_zero
#print axioms Dilation.rho_pos
#print axioms Dilation.rho_cont
#print axioms Dilation.rho_left
#print axioms Dilation.rho_right
#print axioms Dilation.rho_integrable
#print axioms Dilation.H_left
#print axioms Dilation.H_right
#print axioms Dilation.H_pos
#print axioms Dilation.pencil_F
#print axioms Dilation.F_pencil
#print axioms Dilation.pencil_first
#print axioms Dilation.StrongPencil.pos
#print axioms Dilation.mass_tail
#print axioms Dilation.pencil_tail
#print axioms Dilation.pivot_forward
#print axioms Dilation.pivot_backward
#print axioms Dilation.pivot_safe
#print axioms Dilation.hit_cont
#print axioms Dilation.hit_nn
#print axioms Dilation.hit_cap
#print axioms Dilation.hit_zero
#print axioms Dilation.hit_minor
#print axioms Dilation.Residue.size_pos
#print axioms Dilation.Residue.size_le
#print axioms Dilation.Residue.gain_le
#print axioms Dilation.Residue.after_size
#print axioms Dilation.Residue.gain_law
#print axioms Dilation.cross_comm
#print axioms Dilation.cross_expand
#print axioms Dilation.cross_psd
#print axioms Dilation.kron_eq
#print axioms Dilation.bound_kron
#print axioms Dilation.audit_start
#print axioms Dilation.audit_next
#print axioms Dilation.pivot_cast
#print axioms Dilation.auditPivot_sound
#print axioms Dilation.audit_F
#print axioms Dilation.power_exp
#print axioms Dilation.rho_power_le
#print axioms Dilation.radius
#print axioms Dilation.moment_majorant
#print axioms Dilation.moment_integrable
#print axioms Dilation.moment_deriv
#print axioms Dilation.H_deriv
#print axioms Dilation.rays_compact
#print axioms Dilation.cap_attained
#print axioms Dilation.mix_sq
#print axioms Dilation.mix_ray
#print axioms Dilation.mix_cost
#print axioms Dilation.mix_step
#print axioms Dilation.Ray.chain_bounds
#print axioms Dilation.Ray.chain_first
#print axioms Dilation.Ray.chain_log
#print axioms Dilation.Ray.weighted
#print axioms Dilation.Ray.tilted_upper
#print axioms Dilation.form_abs
#print axioms Dilation.chain_upper
#print axioms Dilation.mean_int
#print axioms Dilation.mean_gain
#print axioms Dilation.tolerance_pos
#print axioms Dilation.select_choice
#print axioms Dilation.pad_apply
#print axioms Dilation.pad_out
#print axioms Dilation.pad_sum
#print axioms Dilation.pad_mass
#print axioms Dilation.pad_form
#print axioms Dilation.bound_pullback
#print axioms Dilation.pad_tilt
#print axioms Dilation.Ray.pair
#print axioms Dilation.pairMean_swap
#print axioms Dilation.law_shift
#print axioms Dilation.pairMean_gap
#print axioms Dilation.meanLog_deriv
#print axioms Dilation.centered_identity
#print axioms Dilation.centered_int
#print axioms Dilation.centered_value
#print axioms Dilation.layer_comparison
#print axioms Dilation.layer_variance
#print axioms Dilation.curvature
#print axioms Dilation.meshTable
#print axioms Dilation.meshBounds
#print axioms Dilation.meshUpper
#print axioms Dilation.chord_F
#print axioms Dilation.gap_cubic
#print axioms Dilation.sign_sq
#print axioms Dilation.sign_toggle
#print axioms Dilation.sign_same
#print axioms Dilation.signed_toggle
#print axioms Dilation.toggle_mean
#print axioms Dilation.sign_moments
#print axioms Dilation.stair_norm
#print axioms Dilation.stair_cross
#print axioms Dilation.chain_gram
#print axioms Dilation.stair_ne
#print axioms Dilation.stair_support
#print axioms Dilation.TwoInt.add
#print axioms Dilation.TwoInt.scale
#print axioms Dilation.half_integral
#print axioms Dilation.exp_left
#print axioms Dilation.exp_right
#print axioms Dilation.wheel_inj
#print axioms Dilation.wheel_norm
#print axioms Dilation.wheel_zero
#print axioms Dilation.wheel_add
#print axioms Dilation.unit_conj
#print axioms Dilation.orth_shift
#print axioms Dilation.wheel_pow
#print axioms Dilation.wheel_orth
#print axioms Dilation.hLog_deriv
#print axioms Dilation.hLog_deriv₂
#print axioms Dilation.mulH_deriv
#print axioms Dilation.layer_deriv
#print axioms Dilation.layer_increasing
#print axioms Dilation.layer_convex
#print axioms Dilation.hLog_convex
#print axioms Dilation.Phi_deriv
#print axioms Dilation.Phi_strict
#print axioms Dilation.form_dot
#print axioms Dilation.form_diag
#print axioms Dilation.axes_mul
#print axioms Dilation.mul_axes
#print axioms Dilation.diag_form
#print axioms Dilation.mass_axes
#print axioms Dilation.mass_from
#print axioms Dilation.form_from
#print axioms Dilation.eigenvector_test
#print axioms Dilation.top_ge
#print axioms Dilation.top_attained
#print axioms Dilation.top_bound
#print axioms Dilation.bound_top
#print axioms Dilation.mass_pos
#print axioms Dilation.cubic_upper
#print axioms Dilation.cubic_lower
#print axioms Dilation.cubic_enclosure
#print axioms Dilation.inverse_trial
#print axioms Dilation.Supported.mul
#print axioms Dilation.Supported.divisor
#print axioms Dilation.Supported.out
#print axioms Dilation.phase_norm
#print axioms Dilation.phase_one
#print axioms Dilation.phase_mul
#print axioms Dilation.phase_add
#print axioms Dilation.phase_at
#print axioms Dilation.phase_distinct
#print axioms Dilation.phase_orth
#print axioms Dilation.real_average
#print axioms Dilation.conj_average
#print axioms Dilation.spin_zero
#print axioms Dilation.spin_mod
#print axioms Dilation.spin_two
#print axioms Dilation.spin_four
#print axioms Dilation.roll_eq
#print axioms Dilation.roll_cont
#print axioms Dilation.toss_cont
#print axioms Dilation.toss_second
#print axioms Dilation.toss_fourth
#print axioms Dilation.roll_integral
#print axioms Dilation.toss_sq
#print axioms Dilation.toss_energy
#print axioms Dilation.toss_energy_fourth
#print axioms Dilation.toss_weighted
#print axioms Dilation.gram_sum
#print axioms Dilation.gram_psd
#print axioms Dilation.gram_symm
#print axioms Dilation.tensor_gram
#print axioms Dilation.bound_transport
#print axioms Dilation.bound_tensor
#print axioms Dilation.half_in
#print axioms Dilation.Phi_left
#print axioms Dilation.Phi_right
#print axioms Dilation.unique_crossing
#print axioms Dilation.a₀_mem
#print axioms Dilation.Phi_zero
#print axioms Dilation.s₀_range
#print axioms Dilation.RangeOK.q_pos
#print axioms Dilation.RangeOK.q_lb
#print axioms Dilation.RangeOK.q_ub
#print axioms Dilation.RangeOK.a_mem
#print axioms Dilation.RangeOK.a_pos
#print axioms Dilation.RangeOK.sq_eq
#print axioms Dilation.RangeOK.sa_eq
#print axioms Dilation.q_eq
#print axioms Dilation.alpha_anti
#print axioms Dilation.alpha_s₀
#print axioms Dilation.Phi_sign_lt
#print axioms Dilation.Phi_sign_gt
#print axioms Dilation.form_damp
#print axioms Dilation.damp_gram
#print axioms Dilation.primeBound_nn
#print axioms Dilation.bound_damped
#print axioms Dilation.tensor_chain
#print axioms Dilation.left_values
#print axioms Dilation.right_values
#print axioms Dilation.left_point
#print axioms Dilation.right_point
#print axioms Dilation.H_enclosure
#print axioms Dilation.moment_enclosure
#print axioms Dilation.vanish_some
#print axioms Dilation.below_high
#print axioms Dilation.minmax_lower
#print axioms Dilation.minmax_upper
#print axioms Dilation.pair_variance
#print axioms Dilation.price_pos
#print axioms Dilation.keep_pair
#print axioms Dilation.two_tails
#print axioms Dilation.pair_projection
#print axioms Dilation.mass_joint
#print axioms Dilation.mass_keep
#print axioms Dilation.centre_gap
#print axioms Dilation.log_price
#print axioms Dilation.synthC_expand
#print axioms Dilation.point_mean
#print axioms Dilation.integral_mean
#print axioms Dilation.centered_power
#print axioms Dilation.weighted_scatter
#print axioms Dilation.toss_select
#print axioms Dilation.centered_sum
#print axioms Dilation.spectrum_scatter
#print axioms Dilation.cosine_square
#print axioms Dilation.cosine_cost
#print axioms Dilation.transform
#print axioms Dilation.H_integral
#print axioms Dilation.density_scale
#print axioms Dilation.change_density
#print axioms Dilation.density_value
#print axioms Dilation.J_eq
#print axioms Dilation.decay_pos
#print axioms Dilation.decay_lt_one
#print axioms Dilation.decay_eq
#print axioms Dilation.decay_mul
#print axioms Dilation.decay_anti
#print axioms Dilation.G_eq
#print axioms Dilation.G_symm
#print axioms Dilation.G_diag
#print axioms Dilation.G_pos
#print axioms Dilation.exp_dist
#print axioms Dilation.Primes.kernel
#print axioms Dilation.Primes.damping
#print axioms Dilation.two_roots
#print axioms Dilation.pairs_kernel
#print axioms Dilation.tensor_test
#print axioms Dilation.swapped_test
#print axioms Dilation.fourth_paired
#print axioms Dilation.Block.pos
#print axioms Dilation.Block.energy_nn
#print axioms Dilation.pad_keep
#print axioms Dilation.makeBlock_capped
#print axioms Dilation.makeBlock_based
#print axioms Dilation.makeBlock_eq
#print axioms Dilation.block_retention
#print axioms Dilation.block_profit
#print axioms Dilation.bound_embed
#print axioms Dilation.Primes.compress
#print axioms Dilation.Primes.uniform
#print axioms Dilation.modulation_mean
#print axioms Dilation.joint_orth
#print axioms Dilation.modulation_mul
#print axioms Dilation.main_cont
#print axioms Dilation.main_second
#print axioms Dilation.main_squared
#print axioms Dilation.main_fourth
#print axioms Dilation.main_fourth_le
#print axioms Dilation.scaleJ_pos
#print axioms Dilation.leadJ_pos
#print axioms Dilation.C_pos
#print axioms Dilation.J_positive
#print axioms Dilation.q_ell
#print axioms Dilation.stationarity
#print axioms Dilation.cstar_formula
#print axioms Dilation.leadJ_add
#print axioms Dilation.strict_main
#print axioms Dilation.C_inf
#print axioms Dilation.discrete_integral
#print axioms Dilation.head_decay
#print axioms Dilation.tail_decay
#print axioms Dilation.exp_for_left
#print axioms Dilation.exp_for_right
#print axioms Dilation.sign_at_left
#print axioms Dilation.sign_at_right
#print axioms Dilation.crossing_bracket
#print axioms Dilation.special_fourth
#print axioms Dilation.edge_bracket
#print axioms Dilation.leadJ_deriv
#print axioms Dilation.A₁_deriv
#print axioms Dilation.bend_pos
#print axioms Dilation.bend_eq
#print axioms Dilation.uMean_eq
#print axioms Dilation.firstTerm_eq
#print axioms Dilation.firstTerm_neg
#print axioms Dilation.firstTerm_pos
#print axioms Dilation.firstTerm_zero
#print axioms Dilation.second_at_zero
#print axioms Dilation.secondTerm_pos
#print axioms Dilation.gram_triangular
#print axioms Dilation.Primes.positive
#print axioms Dilation.score_eq
#print axioms Dilation.score_le
#print axioms Dilation.dual_eq
#print axioms Dilation.dual_cont
#print axioms Dilation.logMean_nn
#print axioms Dilation.logMean_le
#print axioms Dilation.balance
#print axioms Dilation.dual_min
#print axioms Dilation.mirror_unique
#print axioms Dilation.reflected_product
#print axioms Dilation.mirror_cont
#print axioms Dilation.mirror_exact
#print axioms Dilation.budget_duality
#print axioms Dilation.dual_block
#print axioms Dilation.leadJ_jet
#print axioms Dilation.main_jet
#print axioms Dilation.mean_jet
#print axioms Dilation.A₁_jet
#print axioms Dilation.A₂_jet
#print axioms Dilation.square_shift
#print axioms Dilation.model_expansion
#print axioms Dilation.mem_segment
#print axioms Dilation.card_segment
#print axioms Dilation.seg_nonempty
#print axioms Dilation.idx_pos
#print axioms Dilation.idx_le
#print axioms Dilation.mem_primes
#print axioms Dilation.primes_ok
#print axioms Dilation.factors_le
#print axioms Dilation.matrix_symm
#print axioms Dilation.definite
#print axioms Dilation.eigen_pos
#print axioms Dilation.edge_pos
#print axioms Dilation.eigen_count
#print axioms Dilation.matrix_bound
#print axioms Dilation.edge_le
#print axioms Dilation.nat_upper
#print axioms Dilation.warp_quad
#print axioms Dilation.trans_quad
#print axioms Dilation.spread_quad
#print axioms Dilation.numer_quad
#print axioms Dilation.warp_error
#print axioms Dilation.centre_price
#print axioms Dilation.model_cont
#print axioms Dilation.optimum_cont
#print axioms Dilation.model_zero
#print axioms Dilation.optimum_zero
#print axioms Dilation.cubic_absorb
#print axioms Dilation.model_min
#print axioms Dilation.Li_bounds
#print axioms Dilation.PNT.relative
#print axioms Dilation.PNT.precision
#print axioms Dilation.QuantPNT.precision
#print axioms Dilation.U_deriv
#print axioms Dilation.jacobianU_ge
#print axioms Dilation.U_left
#print axioms Dilation.U_right
#print axioms Dilation.U_mag
#print axioms Dilation.transPoly_eq
#print axioms Dilation.spread_eq
#print axioms Dilation.warpBound_nn
#print axioms Dilation.densityRatio_bound
#print axioms Dilation.density_cont
#print axioms Dilation.density_pos
#print axioms Dilation.density_anti
#print axioms Dilation.density_first
#print axioms Dilation.density_second
#print axioms Dilation.density_polynomial
#print axioms Dilation.weight_value
#print axioms Dilation.mem_to
#print axioms Dilation.primesTo_ok
#print axioms Dilation.band_ok
#print axioms Dilation.mem_band
#print axioms Dilation.primeBand_card
#print axioms Dilation.heads_integral
#print axioms Dilation.heads_value
#print axioms Dilation.slice_value
#print axioms Dilation.envelope_nn
#print axioms Dilation.envelope_cont
#print axioms Dilation.envelope_integrable
#print axioms Dilation.density_envelope
#print axioms Dilation.weight_bound
#print axioms Dilation.prime_abel
#print axioms Dilation.major_nn
#print axioms Dilation.tail_weight
#print axioms Dilation.outside_integral
#print axioms Dilation.Narrow.in_band
#print axioms Dilation.Narrow.band_pos
#print axioms Dilation.Narrow.endpoint
#print axioms Dilation.warped_band
#print axioms Dilation.weight_tail_bound
#print axioms Dilation.transfer_error
#print axioms Dilation.shift_positive
#print axioms Dilation.logKernel_cont
#print axioms Dilation.logKernel_eq
#print axioms Dilation.intError_nn
#print axioms Dilation.integral_cubic
#print axioms Dilation.xLo_pos
#print axioms Dilation.xHi_pos
#print axioms Dilation.Narrow.gap
#print axioms Dilation.Narrow.xLo_top
#print axioms Dilation.Narrow.xHi_top
#print axioms Dilation.Narrow.loHi
#print axioms Dilation.window_ok
#print axioms Dilation.mem_window
#print axioms Dilation.core_nn
#print axioms Dilation.core_le
#print axioms Dilation.core_tail
#print axioms Dilation.core_anti
#print axioms Dilation.decay_cont
#print axioms Dilation.core_cont
#print axioms Dilation.squareCost_pos
#print axioms Dilation.rowCost_pos
#print axioms Dilation.prime_one
#print axioms Dilation.prime_denom
#print axioms Dilation.decay_sq
#print axioms Dilation.Primes.squares
#print axioms Dilation.Primes.loss
#print axioms Dilation.Primes.row_cost
#print axioms Dilation.Primes.core_head
#print axioms Dilation.Primes.core_far
#print axioms Dilation.core_scaled
#print axioms Dilation.core_integral
#print axioms Dilation.boundary_cost
#print axioms Dilation.small_primes
#print axioms Dilation.far_comparison
#print axioms Dilation.far_primes
#print axioms Dilation.core_near
#print axioms Dilation.upper_primes
#print axioms Dilation.Precision.window
#print axioms Dilation.mainIntegral_bound
#print axioms Dilation.prime_compare
#print axioms Dilation.proxy_estimate
#print axioms Dilation.finite_geo
#print axioms Dilation.Primes.box_sum
#print axioms Dilation.Primes.rankin
#print axioms Dilation.height_low
#print axioms Dilation.height_high
#print axioms Dilation.window_log
#print axioms Dilation.window_card
#print axioms Dilation.window_decay
#print axioms Dilation.shift_small
#print axioms Dilation.variance_rate
#print axioms Dilation.variance_small
#print axioms Dilation.retention_rate
#print axioms Dilation.choose_narrow
#print axioms Dilation.rankin_cost
#print axioms Dilation.sparse_bound
#print axioms Dilation.Block.window_friable
#print axioms Dilation.Block.sparse
#print axioms Dilation.cap_error
#print axioms Dilation.slack_small
#print axioms Dilation.need_ge
#print axioms Dilation.outside_factors
#print axioms Dilation.Primes.part_pos
#print axioms Dilation.Primes.part_based
#print axioms Dilation.Primes.part_dvd
#print axioms Dilation.Primes.split_eq
#print axioms Dilation.Primes.log_part
#print axioms Dilation.Primes.split_log
#print axioms Dilation.discard_le
#print axioms Dilation.Precision.zero
#print axioms Dilation.cube_vanish
#print axioms Dilation.inv_vanish
#print axioms Dilation.model_tends
#print axioms Dilation.optimum_tends
#print axioms Dilation.proxy_tends
#print axioms Dilation.need_tends
#print axioms Dilation.need_gap
#print axioms Dilation.prices_interval
#print axioms Dilation.Attain.weaken
#print axioms Dilation.gap_enough
#print axioms Dilation.finite_lower
#print axioms Dilation.finite_upper
#print axioms Dilation.Attain.edge
#print axioms Dilation.Enclose.edge_error
#print axioms Dilation.sandwich
#print axioms Dilation.leading_window
#print axioms Dilation.sharp_window
#print axioms Dilation.loglog_pos
#print axioms Dilation.exp_loglog
#print axioms Dilation.T_eq
#print axioms Dilation.T_pos
#print axioms Dilation.log_nat_top
#print axioms Dilation.loglog_top
#print axioms Dilation.T_top
#print axioms Dilation.tenth
#print axioms Dilation.edge_limit
#print axioms Dilation.edge_precision
#print axioms Dilation.edge_expansion
#print axioms Dilation.G_self
#print axioms Dilation.fresh_window
#print axioms Dilation.Fresh.inj
#print axioms Dilation.Fresh.kernel
#print axioms Dilation.initial_prime
#print axioms Dilation.initial_sub
#print axioms Dilation.discard_estimate
#print axioms Dilation.rates_cost
#print axioms Dilation.count_cut
#print axioms Dilation.divWeight_nn
#print axioms Dilation.divWeight_diag
#print axioms Dilation.divWeight_rpow
#print axioms Dilation.divWeight_mul
#print axioms Dilation.gcd_log
#print axioms Dilation.G_lcm
#print axioms Dilation.divWeight_product
#print axioms Dilation.divGram_nn
#print axioms Dilation.divGram_lower
#print axioms Dilation.place_top
#print axioms Dilation.exp_place
#print axioms Dilation.tau_add
#print axioms Dilation.offset_ratio
#print axioms Dilation.tau_ratio
#print axioms Dilation.T_ratio
#print axioms Dilation.depth_pos
#print axioms Dilation.depth_eq
#print axioms Dilation.depth_lt
#print axioms Dilation.charge_nn
#print axioms Dilation.charge_mono
#print axioms Dilation.tau_mono
#print axioms Dilation.T_upper
#print axioms Dilation.T_fraction
#print axioms Dilation.primeMatrix_value
#print axioms Dilation.primeMatrix_form
#print axioms Dilation.gap_pos
#print axioms Dilation.primeMatrix_bound
#print axioms Dilation.lift_mass
#print axioms Dilation.Fresh.replicaForm
#print axioms Dilation.Fresh.replicaPos
#print axioms Dilation.Block.mass_pos
#print axioms Dilation.lifted_count
#print axioms Dilation.cutCost_limit
#print axioms Dilation.cutCost_eq
#print axioms Dilation.count_upper
#print axioms Dilation.zetaBound_pos
#print axioms Dilation.decay_total
#print axioms Dilation.divWeight_total
#print axioms Dilation.divGram_upper
#print axioms Dilation.divGram_gap
#print axioms Dilation.strict_saving
#print axioms Dilation.critical_saving
#print axioms Dilation.price_gap
#print axioms Dilation.two_power_top
#print axioms Dilation.dyadic_price
#print axioms Dilation.Budget.dyadic
#print axioms Dilation.supply_ok
#print axioms Dilation.mem_supply
#print axioms Dilation.supply_log
#print axioms Dilation.many_primes
#print axioms Dilation.supply_size
#print axioms Dilation.supply_far
#print axioms Dilation.fresh_supply
#print axioms Dilation.replica_log
#print axioms Dilation.count_replica
#print axioms Dilation.count_lower
#print axioms Dilation.overlap_upper
#print axioms Dilation.lcm_index
#print axioms Dilation.overlap_lower
#print axioms Dilation.packet_cont
#print axioms Dilation.trig_sq
#print axioms Dilation.packet_vec
#print axioms Dilation.packet_power
#print axioms Dilation.packet_le
#print axioms Dilation.trig_diff
#print axioms Dilation.packetTail_zero
#print axioms Dilation.Envelope.synth
#print axioms Dilation.Synth.error
#print axioms Dilation.D_apply
#print axioms Dilation.divisor_formula
#print axioms Dilation.convD_eq
#print axioms Dilation.D_real
#print axioms Dilation.D_abs
#print axioms Dilation.gram_apply_le
#print axioms Dilation.D_upper
#print axioms Dilation.divGram_apply
#print axioms Dilation.D_block
#print axioms Dilation.Block.pool_one
#print axioms Dilation.Block.pool_cases
#print axioms Dilation.Block.pool_pos
#print axioms Dilation.Block.support
#print axioms Dilation.Block.modes_supported
#print axioms Dilation.Block.pool_ratio
#print axioms Dilation.Block.amp_nn
#print axioms Dilation.Block.label_supported
#print axioms Dilation.Block.cell_inj
#print axioms Dilation.Block.cell_mass
#print axioms Dilation.Block.load_eq
#print axioms Dilation.Block.energy_le_load
#print axioms Dilation.missed_pair
#print axioms Dilation.Block.le_edge
#print axioms Dilation.buffer_block
#print axioms Dilation.D_one
#print axioms Dilation.count_bounds
#print axioms Dilation.count_positive
#print axioms Dilation.count_limit
#print axioms Dilation.hat_ae
#print axioms Dilation.hat_ext
#print axioms Dilation.trig_hat
#print axioms Dilation.Synth.hat_nat
#print axioms Dilation.Synth.admissible
#print axioms Dilation.Admissible.series
#print axioms Dilation.packet_dilate
#print axioms Dilation.trig_corr
#print axioms Dilation.Synth.corr
#print axioms Dilation.trig_bound
#print axioms Dilation.gram_bound
#print axioms Dilation.Block.height_pos
#print axioms Dilation.Block.row_le
#print axioms Dilation.Block.col_le
#print axioms Dilation.Block.label_le
#print axioms Dilation.Block.pair_le
#print axioms Dilation.Block.single_le
#print axioms Dilation.Block.mirror_le
#print axioms Dilation.Block.primary_cont
#print axioms Dilation.Block.mirror_continuous
#print axioms Dilation.Block.primary_second
#print axioms Dilation.Block.primary_fourth
#print axioms Dilation.Block.mirror_small
#print axioms Dilation.retreat_top
#print axioms Dilation.retreat_bounds
#print axioms Dilation.retreat_gap
#print axioms Dilation.tau_retreat
#print axioms Dilation.coarse_edge
#print axioms Dilation.retreat_budget
#print axioms Dilation.size_idx
#print axioms Dilation.eigen_ordered
#print axioms Dilation.ordered_decreasing
#print axioms Dilation.ordered_positive
#print axioms Dilation.matrix_definite
#print axioms Dilation.ordered_charpoly
#print axioms Dilation.ordered_top
#print axioms Dilation.levelCount_eq
#print axioms Dilation.count_power
#print axioms Dilation.standard_pi
#print axioms Dilation.cosine_envelope
#print axioms Dilation.cosine_formula
#print axioms Dilation.cosine_exists
#print axioms Dilation.IsCosine.admissible
#print axioms Dilation.cosine_trig
#print axioms Dilation.IsCosine.corr_lower
#print axioms Dilation.Block.signal_cont
#print axioms Dilation.Block.signal_second
#print axioms Dilation.Block.signal_weight
#print axioms Dilation.Block.signal_fourth
#print axioms Dilation.Block.penalty_nn
#print axioms Dilation.Block.phase_choice
#print axioms Dilation.D_log_upper
#print axioms Dilation.D_log_lower
#print axioms Dilation.D_lower_level
#print axioms Dilation.divisor_limit
#print axioms Dilation.combo_sq
#print axioms Dilation.combo_vec
#print axioms Dilation.combo_power
#print axioms Dilation.Block.cosine_power
#print axioms Dilation.GramBound.test
#print axioms Dilation.chunk_eq
#print axioms Dilation.chunk_sq
#print axioms Dilation.series_sq
#print axioms Dilation.GramBound.chunks
#print axioms Dilation.opt_bound
#print axioms Dilation.retreat_inverse
#print axioms Dilation.retreat_optimum
#print axioms Dilation.retreat_stable
#print axioms Dilation.control_start
#print axioms Dilation.control_next
#print axioms Dilation.prefix_split
#print axioms Dilation.prefix_le
#print axioms Dilation.control_nn
#print axioms Dilation.prefix_set
#print axioms Dilation.prefix_sq
#print axioms Dilation.control_sq
#print axioms Dilation.vec_abs
#print axioms Dilation.power_max
#print axioms Dilation.Block.combo_cont
#print axioms Dilation.Block.poly_cont
#print axioms Dilation.Block.poly_expand
#print axioms Dilation.Block.sum_coeff
#print axioms Dilation.Block.poly_mass
#print axioms Dilation.Block.poly_scatter
#print axioms Dilation.D_lower_cubic
#print axioms Dilation.divisor_expansion
#print axioms Dilation.cross_inj
#print axioms Dilation.disjoint_power
#print axioms Dilation.isolated_packet
#print axioms Dilation.isolated_le
#print axioms Dilation.unit_restrict
#print axioms Dilation.reduce_preserving
#print axioms Dilation.reduce_repr
#print axioms Dilation.repr_reduce
#print axioms Dilation.repr_preserving
#print axioms Dilation.int_line
#print axioms Dilation.line_hat
#print axioms Dilation.line_periodic
#print axioms Dilation.decay_integer
#print axioms Dilation.line_class
#print axioms Dilation.RealClass.lift
#print axioms Dilation.natural_eq
#print axioms Dilation.Block.crude
#print axioms Dilation.Block.drift_sq
#print axioms Dilation.Block.drift_power
#print axioms Dilation.Block.poly_large
#print axioms Dilation.prefix_mono
#print axioms Dilation.GramBound.maximal
#print axioms Dilation.combo_tendsto
#print axioms Dilation.packet_remove
#print axioms Dilation.outside_bound
#print axioms Dilation.cutD_pos
#print axioms Dilation.cutD_size
#print axioms Dilation.choose_scales
#print axioms Dilation.copy_tail
#print axioms Dilation.copy_card
#print axioms Dilation.dyadic_limit
#print axioms Dilation.ae_subsequence
#print axioms Dilation.ae_sum_of_vec
#print axioms Dilation.majorant_bound
#print axioms Dilation.global_convergence
#print axioms Dilation.real_pair
#print axioms Dilation.Block.script_norm
#print axioms Dilation.Block.script_one
#print axioms Dilation.Block.test_mass
#print axioms Dilation.Block.real_mass
#print axioms Dilation.Block.script_pair
#print axioms Dilation.Block.script_sum
#print axioms Dilation.power_pair
#print axioms Dilation.power_div
#print axioms Dilation.Block.reflection_cont
#print axioms Dilation.Block.reflection_bound
#print axioms Dilation.Block.fit_identity
#print axioms Dilation.Block.completion_loss
#print axioms Dilation.residue_decay
#print axioms Dilation.infinite_hits
#print axioms Dilation.ae_vanish
#print axioms Dilation.mean_square_line
#print axioms Dilation.onLine_limit
#print axioms Dilation.Converges.line
#print axioms Dilation.cosineSeries_eq
#print axioms Dilation.IsCosine.line
#print axioms Dilation.control_summable
#print axioms Dilation.universal_strict
#print axioms Dilation.universal_critical
#print axioms Dilation.Lot.pos
#print axioms Dilation.Ordered.sep
#print axioms Dilation.Ordered.unique
#print axioms Dilation.Cheap.fee
#print axioms Dilation.Cheap.of_log
#print axioms Dilation.finite_ceiling
#print axioms Dilation.finite_price
#print axioms Dilation.Ordered.complete
#print axioms Dilation.smallFee_pos
#print axioms Dilation.Ordered.realization
#print axioms Dilation.copy_room
#print axioms Dilation.copy_price
#print axioms Dilation.copy_high
#print axioms Dilation.Ordered.inj
#print axioms Dilation.Ordered.join
#print axioms Dilation.Ordered.gaps
#print axioms Dilation.Ordered.bill
#print axioms Dilation.Lot.fee_mono
#print axioms Dilation.Ordered.budget
#print axioms Dilation.segment_eq_Ioc
#print axioms Dilation.series_sub
#print axioms Dilation.Ordered.diff
#print axioms Dilation.Ordered.norm_diff
#print axioms Dilation.phase_lot
#print axioms Dilation.copy_mass
#print axioms Dilation.copy_combo
#print axioms Dilation.copy_drift
#print axioms Dilation.Synth.unique
#print axioms Dilation.combo_same
#print axioms Dilation.Fresh.replica_pos
#print axioms Dilation.cosine_lot
#print axioms Dilation.eventual_correction
#print axioms Dilation.phase_price
#print axioms Dilation.little_norm
#print axioms Dilation.actual_hits
#print axioms Dilation.Ordered.unbounded
#print axioms Dilation.concatenate
#print axioms Dilation.generations
#print axioms Dilation.headroom_limits
#print axioms Dilation.cosine_feasible
#print axioms Dilation.simultaneous_cosine
#print axioms Dilation.adaptive_feasible
#print axioms Dilation.adaptive_critical
#print axioms Dilation.Budget.absolute
#print axioms Dilation.majorized_series
#print axioms Dilation.cosine_comparison
#print axioms Dilation.cosine_critical
#print axioms Dilation.line_norm
#print axioms Dilation.UnboundedL2.line
#print axioms Dilation.UnboundedBoth.line
#print axioms Dilation.cosine_lift
#print axioms Dilation.same_cosine
#print axioms Dilation.zeta_piece
#print axioms Dilation.zeta_converges
#print axioms Dilation.multiples
#print axioms Dilation.divisor_gram_exact
#print axioms Dilation.overlap_exact
#print axioms Dilation.overlap_limit
#print axioms Dilation.IsCosine.corr_exact
#print axioms Dilation.line_correlation
#print axioms Dilation.cosine_gram_exact
#print axioms Dilation.gram_exact_bound
#print axioms Dilation.theoremTwoA
#print axioms Dilation.theoremTwoB
#print axioms Dilation.critical_positive
#print axioms Dilation.critical_negative
#print axioms Dilation.cosine_real
#print axioms Dilation.LargeNorm.excludes
#print axioms Dilation.LargePoint.excludes
#print axioms Dilation.inf_criterion
#print axioms Dilation.critical_infima
#print axioms Dilation.Paper.prime_input
#print axioms Dilation.Paper.quantitative_input
#print axioms Dilation.Paper.range_convention
#print axioms Dilation.Paper.scale_convention
#print axioms Dilation.Paper.entry
#print axioms Dilation.Paper.ray_convention
#print axioms Dilation.Paper.sharp_constant
#print axioms Dilation.Paper.class_convention
#print axioms Dilation.Paper.budget_convention
#print axioms Dilation.Paper.natural_order
#print axioms Dilation.Paper.theorem_one_a
#print axioms Dilation.Paper.theorem_one_b
#print axioms Dilation.Paper.theorem_two_a
#print axioms Dilation.Paper.theorem_two_b
#print axioms Dilation.Paper.theorem_two_infima
#print axioms Dilation.Paper.crossing_formula
#print axioms Dilation.Paper.theorem_three_a
#print axioms Dilation.Paper.correction
#print axioms Dilation.Paper.correction_signs
#print axioms Dilation.Paper.theorem_three_b
#print axioms Dilation.Paper.theorem_three_c_below
#print axioms Dilation.Paper.theorem_three_c_above
#print axioms Dilation.Paper.corollary_one
#print axioms Dilation.Paper.corollary_one_precise
#print axioms Dilation.Paper.coefficient_integrals
#print axioms Dilation.Paper.quantitative_implies_classical
