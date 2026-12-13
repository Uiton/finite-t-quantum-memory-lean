import MemoryProofs
import Lean.Util.CollectAxioms

/-
Inspect all public theorems in the companion as a single dependency closure.
The individual prints below make the main mathematical statements easy to audit.
-/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (name, info) =>
    if (`MemoryProofs).isPrefixOf name && (info matches .thmInfo _) then some name else none
  for moduleName in env.header.moduleNames do
    if moduleName.getPrefix == `MemoryProofs then logInfo m!"LOADED {moduleName}"
  if names.isEmpty then throwError "No companion theorems were loaded"
  let (_, closure) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for a in closure.axioms do
    unless allowed.contains a do throwError "Unexpected transitive axiom {a}"
  logInfo m!"AUDITED {names.length} public theorem declarations in MemoryProofs; axioms {closure.axioms}."

#print axioms MemoryProofs.BinarySection.minimum_corrects
#print axioms MemoryProofs.BinarySection.safe_of_kernel_dist
#print axioms MemoryProofs.CSSFrame.corrects_of_stabilizer_section
#print axioms MemoryProofs.CSSFrame.site_safe_commutes
#print axioms MemoryProofs.SafeSwap.total_safe_commutes
#print axioms MemoryProofs.PhysicalCNOT.native_double_energy
#print axioms MemoryProofs.PhysicalCNOT.native_commutes
#print axioms MemoryProofs.PhysicalCNOT.native_imaginary_time
#print axioms MemoryProofs.SingleZ.energy_witness
#print axioms MemoryProofs.SingleZ.energy_not_invariant
#print axioms MemoryProofs.Thermal.double_cs
#print axioms MemoryProofs.Thermal.collar_all_times
#print axioms MemoryProofs.Gibbs.exact_collar
#print axioms MemoryProofs.Barrier.compressed_barrier
#print axioms MemoryProofs.Sylvester.separated
#print axioms MemoryProofs.Sylvester.shell_decay
#print axioms MemoryProofs.InnerCode.greedy_linear
#print axioms MemoryProofs.InnerCode.protected_record
#print axioms MemoryProofs.Characters.completed_energy
#print axioms MemoryProofs.Characters.raw_sum
#print axioms MemoryProofs.Cover.transfer_pairing
#print axioms MemoryProofs.Cover.odd_transfer

#print axioms MemoryProofs.NumberCore.ccr
#print axioms MemoryProofs.FreeOscillator.oscillator_wick
#print axioms MemoryProofs.NumberCutoff.normalized_cutoff
#print axioms MemoryProofs.NumberCutoff.fock_similarity
#print axioms MemoryProofs.NumberCutoff.physical_number_limit
#print axioms MemoryProofs.Modes.cell_covariance
#print axioms MemoryProofs.Modes.rectangular_words
#print axioms MemoryProofs.GridBath.forward_reservoir_word
#print axioms MemoryProofs.GridBath.reservoir_word
#print axioms MemoryProofs.CutoffLimit.rect_bound
#print axioms MemoryProofs.CutoffLimit.partition_ratio
#print axioms MemoryProofs.CutoffLimit.positive_form_limit
#print axioms MemoryProofs.WickLists.eval_pinned
#print axioms MemoryProofs.PinnedWick.label_sum
#print axioms MemoryProofs.PinnedWick.pinned_sum
#print axioms MemoryProofs.PinnedWick.eighth_moment
#print axioms MemoryProofs.GaussianMoments.gaussian_tilt
#print axioms MemoryProofs.FieldBounds.form_factor
#print axioms MemoryProofs.GaussianUV.fixed_hardware
#print axioms MemoryProofs.GaussianUV.calibrated_hardware
#print axioms MemoryProofs.Dyson.duhamel
#print axioms MemoryProofs.SpinWords.local_norm
#print axioms MemoryProofs.SpinWords.short_history
#print axioms MemoryProofs.TraceEstimates.partition_lower
#print axioms MemoryProofs.TraceEstimates.work_identity
#print axioms MemoryProofs.PhysicalMoments.contour_orders
#print axioms MemoryProofs.PhysicalMoments.clean_matrix
#print axioms MemoryProofs.PhysicalMoments.pulse_matrix
#print axioms MemoryProofs.PhysicalMoments.pinned_gibbs
#print axioms MemoryProofs.PhysicalMoments.joint_collar
#print axioms MemoryProofs.TensorReservoir.physical_normalization
#print axioms MemoryProofs.TensorReservoir.forward_continuum
#print axioms MemoryProofs.TensorReservoir.continuum
#print axioms MemoryProofs.OperationalLimit.diamond_converges
#print axioms MemoryProofs.ChannelExhaustion.protocol
#print axioms MemoryProofs.OrderedVolume.contour_volume
#print axioms MemoryProofs.OrderedVolume.spin_trace
#print axioms MemoryProofs.ResolventLimit.hermitian_resolvent
#print axioms MemoryProofs.ResolventLimit.from_graph_core

#print axioms MemoryProofs.LabelledDyson.interaction_sum
#print axioms MemoryProofs.BranchExpansion.Expansion.trace_orders
#print axioms MemoryProofs.DrivenContour.Chip.petz_work
#print axioms MemoryProofs.ContourIntegrals.work_word
#print axioms MemoryProofs.TensorDynamics.pulse_cnot
#print axioms MemoryProofs.NativeDrive.native_endpoint
#print axioms MemoryProofs.NativeDrive.local_path
#print axioms MemoryProofs.DecodedSafety.safe_word
#print axioms MemoryProofs.DecodedSafety.endpoint_safe
#print axioms MemoryProofs.ProtocolMoments.clean
#print axioms MemoryProofs.ProtocolMoments.pulse
#print axioms MemoryProofs.ProtocolMoments.high_support
#print axioms MemoryProofs.ProtocolMoments.pinned
#print axioms MemoryProofs.PurifiedCollar.pin_after
#print axioms MemoryProofs.AnalyticProtocol.pinned_orbit
#print axioms MemoryProofs.AnalyticProtocol.local_rate
#print axioms MemoryProofs.CarrierSwap.ideal_channel
#print axioms MemoryProofs.ReducedChannel.two_displacement
#print axioms MemoryProofs.SwapTransport.Path.move
#print axioms MemoryProofs.SwapTransport.driven_orbit
#print axioms MemoryProofs.DecodedProtocol.telescope
#print axioms MemoryProofs.ProtocolSwapBound.protocol
#print axioms MemoryProofs.ChannelHistories.protocol_entries
#print axioms MemoryProofs.ReducedLimits.exhaustion
#print axioms MemoryProofs.ReservoirDomain.selfAdjoint_of_onto
#print axioms MemoryProofs.ReservoirDomain.injective_of_onto
#print axioms MemoryProofs.OccupationSpace.adj_at
#print axioms MemoryProofs.FockHamiltonian.Ladders.action
#print axioms MemoryProofs.FiniteModes.physical_action
#print axioms MemoryProofs.FiniteModes.selfAdjoint
#print axioms MemoryProofs.FiniteModes.domain
#print axioms MemoryProofs.FiniteModes.creation_vacuum
#print axioms MemoryProofs.OccupationLimit.box_equation
#print axioms MemoryProofs.OccupationLimit.finite_mode_resolvent
#print axioms MemoryProofs.BoxOscillator.rotated
#print axioms MemoryProofs.BoxOscillator.product_entry
#print axioms MemoryProofs.BoxOscillator.trace_word
#print axioms MemoryProofs.ModeTensor.weighted
#print axioms MemoryProofs.ModeTensor.assignments
#print axioms MemoryProofs.BathMatrices.raw_words
#print axioms MemoryProofs.BathMatrices.mesh_rotation
#print axioms MemoryProofs.PhysicalBank.rotate
#print axioms MemoryProofs.PhysicalBank.raw
#print axioms MemoryProofs.PhysicalBank.normalized
#print axioms MemoryProofs.PhysicalBank.forward_bound
#print axioms MemoryProofs.PhysicalBank.reverse_bound
#print axioms MemoryProofs.SpinPartition.lower
#print axioms MemoryProofs.ForwardSamples.spin_word
#print axioms MemoryProofs.ForwardGibbs.history
#print axioms MemoryProofs.ForwardGibbs.partition_upper
#print axioms MemoryProofs.OrderedIntegrals.limit
#print axioms MemoryProofs.GibbsQuadrature.scalar_integral
#print axioms MemoryProofs.GibbsQuadrature.integral_limits
#print axioms MemoryProofs.GibbsExhaustion.physical_limits
#print axioms MemoryProofs.GibbsExhaustion.continuum_bounds
#print axioms MemoryProofs.DisorderedPartition.ground_lower
#print axioms MemoryProofs.DisorderedPartition.bounds
#print axioms MemoryProofs.GibbsRemainder.continuum
#print axioms MemoryProofs.ReverseSpin.segment_bound
#print axioms MemoryProofs.ReverseSpin.dressed_bound
#print axioms MemoryProofs.ReverseLocality.checks
#print axioms MemoryProofs.CodeWeights.weighted_trace
#print axioms MemoryProofs.CodeWeights.purity
#print axioms MemoryProofs.CodeWeights.mixed
#print axioms MemoryProofs.ReverseWords.sample_eq
#print axioms MemoryProofs.ReverseWords.sample_bound
#print axioms MemoryProofs.ReverseGibbs.scalar_integral
#print axioms MemoryProofs.ReverseGibbs.order
#print axioms MemoryProofs.ReverseGibbs.upper
#print axioms MemoryProofs.ReverseQuadrature.integral_limits
#print axioms MemoryProofs.ReverseExhaustion.physical_limits
#print axioms MemoryProofs.ReverseExhaustion.continuum_upper
#print axioms MemoryProofs.CleanPetz.factorization
#print axioms MemoryProofs.CleanPetz.prepared_trace
#print axioms MemoryProofs.CleanPetz.complex_trace
#print axioms MemoryProofs.CleanPetz.correction_ratio
#print axioms MemoryProofs.CleanPetz.correction_limit
#print axioms MemoryProofs.CleanPetz.finite_lower
#print axioms MemoryProofs.CleanPetz.finite_upper
#print axioms MemoryProofs.CleanPetz.physical_limits
#print axioms MemoryProofs.CleanPetz.continuum_lower
#print axioms MemoryProofs.CleanPetz.continuum_upper
#print axioms MemoryProofs.CleanHardware.certify
#print axioms MemoryProofs.CleanRegister.any_density
#print axioms MemoryProofs.CleanRegister.mixed_register
#print axioms MemoryProofs.OccupationMajorant.geometric_prefix
#print axioms MemoryProofs.OccupationMajorant.finite_bound
#print axioms MemoryProofs.OccupationMajorant.finite_empty
#print axioms MemoryProofs.OccupationLoss.difference
#print axioms MemoryProofs.OccupationLoss.vanishes
#print axioms MemoryProofs.OccupationAssignments.summed_bound
#print axioms MemoryProofs.OccupationAssignments.summed_error
#print axioms MemoryProofs.JointCells.forward
#print axioms MemoryProofs.JointCells.reverse
#print axioms MemoryProofs.JointWords.physical
#print axioms MemoryProofs.JointBank.physical
#print axioms MemoryProofs.JointBank.normalized_bound
#print axioms MemoryProofs.NormalizedSeries.converge
#print axioms MemoryProofs.JointGibbs.partition
#print axioms MemoryProofs.JointGibbs.clean_trace
#print axioms MemoryProofs.JointPetz.microscopic
#print axioms MemoryProofs.JointPetz.hardware
#print axioms MemoryProofs.JointPetz.any_density
#print axioms MemoryProofs.JointPetz.mixed_register
#print axioms MemoryProofs.JointPetz.cofinal
#print axioms MemoryProofs.JointPetz.continuum_upper
#print axioms MemoryProofs.JointContour.ordered
#print axioms MemoryProofs.JointContour.forward
#print axioms MemoryProofs.JointContour.reverse
#print axioms MemoryProofs.JointChannel.normalized
#print axioms MemoryProofs.JointChannel.gibbs
#print axioms MemoryProofs.FreeCutoffRatio.product_formula
#print axioms MemoryProofs.FreeCutoffRatio.diagonal_fails
#print axioms MemoryProofs.FreeCutoffRate.criterion
#print axioms MemoryProofs.EntireWeights.branch
#print axioms MemoryProofs.BranchLimit.branch
#print axioms MemoryProofs.BathFrames.framed_dyson
#print axioms MemoryProofs.RealProgram.tracks
#print axioms MemoryProofs.ThermalProtocols.clean
#print axioms MemoryProofs.ThermalProtocols.dressed_numerator
#print axioms MemoryProofs.ThermalProtocols.equilibrium
#print axioms MemoryProofs.ReservoirChannels.clean_diamond
#print axioms MemoryProofs.ReservoirChannels.interacting_diamond
#print axioms MemoryProofs.ThermalRepresentation.gram_limit
#print axioms MemoryProofs.ThermalUnitary.group
#print axioms MemoryProofs.DoubledSpectrum.covariance
#print axioms MemoryProofs.DoubledSpectrum.kms_reflection
#print axioms MemoryProofs.DoubledSpectrum.detailed_balance
#print axioms MemoryProofs.GaussianVectors.gram_pure
#print axioms MemoryProofs.ContinuumDynamics.realization
#print axioms MemoryProofs.ContinuumDynamics.polynomial_total
#print axioms MemoryProofs.StrongThermalGroup.strong
#print axioms MemoryProofs.UnitaryGenerator.Group.ranges
#print axioms MemoryProofs.UnitaryGenerator.Group.selfAdjoint
#print axioms MemoryProofs.UnitaryGenerator.Group.schrodinger
#print axioms MemoryProofs.GibbsVectorBounds.uniform
#print axioms MemoryProofs.ThermalFunctional.pairing
#print axioms MemoryProofs.ThermalFunctional.normalized
#print axioms MemoryProofs.SpinRepresentation.on_ket
#print axioms MemoryProofs.ObservableProtocols.storage_pulse
#print axioms MemoryProofs.ObservableProtocols.generator
#print axioms MemoryProofs.WickCommutator.adjacent
#print axioms MemoryProofs.GaussianFields.symmetric
#print axioms MemoryProofs.GaussianFields.ccr
#print axioms MemoryProofs.ThermalCCR.one_particle
#print axioms MemoryProofs.ThermalCCR.wick_gram
#print axioms MemoryProofs.ThermalCCR.word_image
#print axioms MemoryProofs.SpectralDyson.equals_history
#print axioms MemoryProofs.SpectralDyson.on_polynomial
#print axioms MemoryProofs.SpectralDyson.selfAdjoint
#print axioms MemoryProofs.SpectralDyson.evolution_equation
#print axioms MemoryProofs.GaussianBath.moment
#print axioms MemoryProofs.DecodedThermalLimit.inherited
#print axioms MemoryProofs.InfiniteProtocol.clean_channel
#print axioms MemoryProofs.InfiniteProtocol.gibbs_channel
#print axioms MemoryProofs.InfiniteProtocol.hardware
#print axioms MemoryProofs.ContourSpinCost.local_of_checks
#print axioms MemoryProofs.ContourSpinCost.local_band
#print axioms MemoryProofs.ContourSpinCost.pinned_short_trace
#print axioms MemoryProofs.ContourSpinCost.shift_word
#print axioms MemoryProofs.ContourSpinCost.four_branch_trace
#print axioms MemoryProofs.ResonantPackets.exchange_shell
#print axioms MemoryProofs.ResonantPackets.generator_hermitian
#print axioms MemoryProofs.ResonantPackets.commutes_shell_function
#print axioms MemoryProofs.ResonantPackets.stationary_joint
#print axioms MemoryProofs.ResonantPackets.stationary_reduced
#print axioms MemoryProofs.ResonantPackets.zero_bare_work
#print axioms MemoryProofs.ResonantPackets.return_tail
#print axioms MemoryProofs.PulseBath.finite_word
#print axioms MemoryProofs.PulseBath.joint_cutoffs
#print axioms MemoryProofs.PulseBath.all_orders
#print axioms MemoryProofs.PulseBath.pinned_cycle
#print axioms MemoryProofs.PulseBath.pinned_forward
#print axioms MemoryProofs.PacketConcentration.binary_moment
#print axioms MemoryProofs.PacketConcentration.across_colors
#print axioms MemoryProofs.PacketConcentration.colored_moment
#print axioms MemoryProofs.PacketConcentration.physical_return
#print axioms MemoryProofs.WorkSamples.coefficient
#print axioms MemoryProofs.WorkSamples.native_letter
#print axioms MemoryProofs.WorkSamples.native_word
#print axioms MemoryProofs.WorkSamples.move_heat
#print axioms MemoryProofs.WorkSamples.bath_frame
#print axioms MemoryProofs.WorkSamples.Path.split_trace
#print axioms MemoryProofs.WorkSamples.Path.gaussian_sample
#print axioms MemoryProofs.ConeMeasurements.expand_block
#print axioms MemoryProofs.ConeMeasurements.factor
#print axioms MemoryProofs.ConeMeasurements.syndrome_product
#print axioms MemoryProofs.ConeMeasurements.scalar_column
#print axioms MemoryProofs.ConeMeasurements.born_row
#print axioms MemoryProofs.ConeMeasurements.within_of_rows
#print axioms MemoryProofs.ConeMeasurements.within_of_cones
#print axioms MemoryProofs.ContourActivities.field_rank
#print axioms MemoryProofs.ContourActivities.scalar_rank
#print axioms MemoryProofs.ContourActivities.reconstruct
#print axioms MemoryProofs.ContourActivities.unique_labels
#print axioms MemoryProofs.ContourActivities.branch_volume
#print axioms MemoryProofs.ContourActivities.allocation_sum
#print axioms MemoryProofs.ContourActivities.collapse_labels
#print axioms MemoryProofs.ContourActivities.wick_orders
#print axioms MemoryProofs.ContourActivities.pulse_orders
#print axioms MemoryProofs.ContourActivities.pulse_sum
#print axioms MemoryProofs.PacketClock.path_tail
#print axioms MemoryProofs.PacketClock.shell_defect
#print axioms MemoryProofs.PacketClock.telescope
#print axioms MemoryProofs.PacketClock.rounded_time
#print axioms MemoryProofs.PacketClock.endpoint
#print axioms MemoryProofs.PacketClock.local_endpoint
#print axioms MemoryProofs.WorkNormalization.free_pos
#print axioms MemoryProofs.WorkNormalization.prob_sum
#print axioms MemoryProofs.WorkNormalization.thermal_trial
#print axioms MemoryProofs.WorkNormalization.joint_shift
#print axioms MemoryProofs.WorkNormalization.field_budget
#print axioms MemoryProofs.WorkNormalization.centered_row
#print axioms MemoryProofs.WorkNormalization.code_diagonal
#print axioms MemoryProofs.WorkNormalization.product_lower
#print axioms MemoryProofs.WorkNormalization.shifted_lower
#print axioms MemoryProofs.WorkNormalization.pulse
#print axioms MemoryProofs.PacketTilt.local_defect
#print axioms MemoryProofs.PacketTilt.total_defect
#print axioms MemoryProofs.PacketTilt.propagator
#print axioms MemoryProofs.PacketTilt.local_commutator
#print axioms MemoryProofs.PacketTilt.gen_skew
#print axioms MemoryProofs.PacketTilt.mean_transfer
#print axioms MemoryProofs.PacketTilt.spectral_moment
#print axioms MemoryProofs.PacketTilt.moment
#print axioms MemoryProofs.NativeWorkSum.simplex_cap
#print axioms MemoryProofs.NativeWorkSum.history
#print axioms MemoryProofs.NativeWorkSum.activity_sum
#print axioms MemoryProofs.NativeWorkSum.four_sum
#print axioms MemoryProofs.NativeWorkSum.bath_product
#print axioms MemoryProofs.NativeWorkSum.separated_trace
#print axioms MemoryProofs.NativeWorkSum.bounded_numerator
#print axioms MemoryProofs.NativeWorkSum.grade_length
#print axioms MemoryProofs.NativeWorkSum.total_length
#print axioms MemoryProofs.NativeWorkSum.finiteFiber
#print axioms MemoryProofs.NativeWorkSum.fiber_bound
#print axioms MemoryProofs.NativeWorkSum.bounded_petz
#print axioms MemoryProofs.NativeWorkSum.gaussian_from_fibers
#print axioms MemoryProofs.PacketDefect.one_layer
#print axioms MemoryProofs.PacketDefect.overlap
#print axioms MemoryProofs.PacketDefect.layers_unit
#print axioms MemoryProofs.PacketDefect.prefix_defect
#print axioms MemoryProofs.PacketDefect.layer_derivative
#print axioms MemoryProofs.PacketDefect.prefix_overlap
#print axioms MemoryProofs.PacketDefect.relative_generator
#print axioms MemoryProofs.PacketDefect.exact_shells
#print axioms MemoryProofs.PacketDefect.shell_size
#print axioms MemoryProofs.PacketDefect.weighted_shells
#print axioms MemoryProofs.PacketDefect.uniform_budget
#print axioms MemoryProofs.PacketDefect.decomposition
#print axioms MemoryProofs.NativeWickCount.parts
#print axioms MemoryProofs.NativeWickCount.scalar_at
#print axioms MemoryProofs.NativeWickCount.field_at
#print axioms MemoryProofs.NativeWickCount.weighted_mask
#print axioms MemoryProofs.NativeWickCount.gaussian_mask
#print axioms MemoryProofs.NativeWickCount.branch_masks
#print axioms MemoryProofs.NativeWickCount.splitWords
#print axioms MemoryProofs.NativeWickCount.degreeWords
#print axioms MemoryProofs.NativeWickCount.joint_mem
#print axioms MemoryProofs.NativeWickCount.field_card
#print axioms MemoryProofs.NativeWickCount.joint_label_sum
#print axioms MemoryProofs.NativeWickCount.joint_branch_orders
#print axioms MemoryProofs.PacketIncidence.mem_touching
#print axioms MemoryProofs.PacketIncidence.cardinal
#print axioms MemoryProofs.PacketIncidence.prefix_from_incidence
#print axioms MemoryProofs.PacketIncidence.raw_sum
#print axioms MemoryProofs.PacketIncidence.raw_defect
#print axioms MemoryProofs.PacketIncidence.raw_with_disorder
#print axioms MemoryProofs.NativeGaussianWork.actual_sample
#print axioms MemoryProofs.NativeGaussianWork.actual_labels
#print axioms MemoryProofs.NativeGaussianWork.bound_sample
#print axioms MemoryProofs.NativeGaussianWork.read_fields
#print axioms MemoryProofs.NativeGaussianWork.sum_trace_order
#print axioms MemoryProofs.NativeGaussianWork.route_all
#print axioms MemoryProofs.NativeGaussianWork.route_nodup
#print axioms MemoryProofs.NativeGaussianWork.native_route_labels
#print axioms MemoryProofs.NativeGaussianWork.native_count_weight
#print axioms MemoryProofs.NativeGaussianWork.native_rates
#print axioms MemoryProofs.NativeGaussianWork.native_mask_rates
#print axioms MemoryProofs.NativeGaussianWork.actual_majorant
#print axioms MemoryProofs.NativeGaussianWork.count_actual_mask
#print axioms MemoryProofs.NativeGaussianWork.integrated
#print axioms MemoryProofs.PacketSupport.mono
#print axioms MemoryProofs.PacketSupport.site
#print axioms MemoryProofs.PacketSupport.disjoint_comm
#print axioms MemoryProofs.PacketSupport.evolution_local
#print axioms MemoryProofs.PacketSupport.action_local
#print axioms MemoryProofs.PacketSupport.action_far
#print axioms MemoryProofs.PacketSupport.cone_exact
#print axioms MemoryProofs.PacketSupport.restricted_local
#print axioms MemoryProofs.PacketSupport.truncate_error
#print axioms MemoryProofs.PacketSupport.exact_cut
#print axioms MemoryProofs.PacketSupport.neighbor_size
#print axioms MemoryProofs.PacketSupport.cone_in_ball
#print axioms MemoryProofs.PacketSupport.disjoint_layer
#print axioms MemoryProofs.PacketSupport.layered_cone
#print axioms MemoryProofs.PacketSupport.ball_size
#print axioms MemoryProofs.PacketSupport.path_truncation
#print axioms MemoryProofs.PacketSupport.local_shells
#print axioms MemoryProofs.NativeOrderTotals.mem_vectors
#print axioms MemoryProofs.NativeOrderTotals.convolution
#print axioms MemoryProofs.NativeOrderTotals.branch_total
#print axioms MemoryProofs.NativeOrderTotals.native_regroup
#print axioms MemoryProofs.NativeOrderTotals.native_total
#print axioms MemoryProofs.NativeOrderTotals.order_bound
#print axioms MemoryProofs.NativeOrderTotals.extensive
#print axioms MemoryProofs.PacketExchangeSupport.indicator_eq
#print axioms MemoryProofs.PacketExchangeSupport.evaluate_diag
#print axioms MemoryProofs.PacketExchangeSupport.lowering_eq
#print axioms MemoryProofs.PacketExchangeSupport.incident_drop
#print axioms MemoryProofs.PacketExchangeSupport.selector_local
#print axioms MemoryProofs.PacketExchangeSupport.adjoint_local
#print axioms MemoryProofs.PacketExchangeSupport.exchange_local
#print axioms MemoryProofs.PacketExchangeSupport.energy_sum_local
#print axioms MemoryProofs.PacketExchangeSupport.physical_selector
#print axioms MemoryProofs.PacketExchangeSupport.contact_on_patch
#print axioms MemoryProofs.PacketExchangeSupport.spectral_slice
#print axioms MemoryProofs.PacketExchangeSupport.zero_contact_on_patch
#print axioms MemoryProofs.PacketExchangeSupport.candidate_count
#print axioms MemoryProofs.PacketExchangeSupport.local_drop_values
#print axioms MemoryProofs.PacketExchangeSupport.contact_size
#print axioms MemoryProofs.PacketExchangeSupport.incident_on_contact
#print axioms MemoryProofs.NativeMaskReindex.realEmbed_apply
#print axioms MemoryProofs.NativeMaskReindex.heat_degree
#print axioms MemoryProofs.NativeMaskReindex.real_degree
#print axioms MemoryProofs.NativeMaskReindex.heat_zero_extension
#print axioms MemoryProofs.NativeMaskReindex.sum_by_masks
#print axioms MemoryProofs.NativeMaskReindex.history_word
#print axioms MemoryProofs.NativeMaskReindex.slots_preserved
#print axioms MemoryProofs.NativeMaskReindex.fixed_order_sum
#print axioms MemoryProofs.NativeMaskReindex.quad_preserved
#print axioms MemoryProofs.NativeMaskReindex.quad_padding_sum
#print axioms MemoryProofs.PacketBoundaryPaths.counts_vanish
#print axioms MemoryProofs.PacketBoundaryPaths.counts_bounds
#print axioms MemoryProofs.PacketBoundaryPaths.volterra_iterate
#print axioms MemoryProofs.PacketBoundaryPaths.factorial_boundary
#print axioms MemoryProofs.PacketBoundaryPaths.integrated_boundary
#print axioms MemoryProofs.PacketBoundaryPaths.norm_truncation
#print axioms MemoryProofs.NativeContourWeight.field_word
#print axioms MemoryProofs.NativeContourWeight.rate_weight
#print axioms MemoryProofs.NativeContourWeight.physical_padding
#print axioms MemoryProofs.NativeContourWeight.padded_product
#print axioms MemoryProofs.NativeContourWeight.contour_reads
#print axioms MemoryProofs.NativeContourWeight.padded_wick
#print axioms MemoryProofs.NativeContourWeight.padded_scalar_split
#print axioms MemoryProofs.NativeContourWeight.physical_wick_total
#print axioms MemoryProofs.NativeContourWeight.allocation_volume
#print axioms MemoryProofs.NativeContourWeight.fixed_fiber
#print axioms MemoryProofs.NativeContourWeight.extensive_from_samples
#print axioms MemoryProofs.PacketLayerBoundary.advance_total
#print axioms MemoryProofs.PacketLayerBoundary.counts_nonneg
#print axioms MemoryProofs.PacketLayerBoundary.counts_total
#print axioms MemoryProofs.PacketLayerBoundary.layer_factorial
#print axioms MemoryProofs.PacketLayerBoundary.layer_boundary
#print axioms MemoryProofs.PacketLayerBoundary.layer_integral
#print axioms MemoryProofs.NativeSpinRates.real_letter_norm
#print axioms MemoryProofs.NativeSpinRates.spin_sample_bound
#print axioms MemoryProofs.NativeSpinRates.sample_from_incidence
#print axioms MemoryProofs.NativeSpinRates.incident_count
#print axioms MemoryProofs.NativeSpinRates.nonempty_check_count
#print axioms MemoryProofs.NativeSpinRates.remote_from_support
#print axioms MemoryProofs.PacketHamiltonianVolterra.propagate_start
#print axioms MemoryProofs.PacketHamiltonianVolterra.propagate_unitary
#print axioms MemoryProofs.PacketHamiltonianVolterra.propagate_continuous
#print axioms MemoryProofs.PacketHamiltonianVolterra.propagate_derivative
#print axioms MemoryProofs.PacketHamiltonianVolterra.local_commutator_inequality
#print axioms MemoryProofs.PacketHamiltonianVolterra.profile_continuous
#print axioms MemoryProofs.PacketHamiltonianVolterra.scheduled_volterra
#print axioms MemoryProofs.PacketHamiltonianVolterra.profile_cap
#print axioms MemoryProofs.PacketHamiltonianVolterra.supported_volterra
#print axioms MemoryProofs.PacketHamiltonianVolterra.profile_forward
#print axioms MemoryProofs.PacketHamiltonianVolterra.integrated_supported_boundary
#print axioms MemoryProofs.NativeCNOTSupport.pair_patch_card
#print axioms MemoryProofs.NativeCNOTSupport.subset_spread
#print axioms MemoryProofs.NativeCNOTSupport.spread_card
#print axioms MemoryProofs.NativeCNOTSupport.pair_gate_local
#print axioms MemoryProofs.NativeCNOTSupport.term_local
#print axioms MemoryProofs.NativeCNOTSupport.pulse_support
#print axioms MemoryProofs.NativeCNOTSupport.real_letter_support
#print axioms MemoryProofs.NativeCNOTSupport.energy_positive
#print axioms MemoryProofs.NativeCNOTSupport.endpoint_weighted
#print axioms MemoryProofs.NativeCNOTSupport.spin_endpoint_weighted
#print axioms MemoryProofs.NativeCNOTSupport.pulse_remote_check
#print axioms MemoryProofs.NativeCNOTSupport.pulse_incident_count
#print axioms MemoryProofs.NativeCNOTSupport.pulse_letter_local
#print axioms MemoryProofs.NativeCNOTSupport.spin_sample_native_cnot
#print axioms MemoryProofs.PacketContactGeometry.overlap_eq_touching
#print axioms MemoryProofs.PacketContactGeometry.overlap_degree
#print axioms MemoryProofs.PacketContactGeometry.patch_in_neighbors
#print axioms MemoryProofs.PacketContactGeometry.site_neighbors_size
#print axioms MemoryProofs.PacketContactGeometry.site_ball_size
#print axioms MemoryProofs.PacketContactGeometry.site_ball_succ
#print axioms MemoryProofs.PacketContactGeometry.site_ball_mono
#print axioms MemoryProofs.PacketContactGeometry.path_patch_in_ball
#print axioms MemoryProofs.PacketContactGeometry.omitted_distance
#print axioms MemoryProofs.PacketContactGeometry.label_multiplicity
#print axioms MemoryProofs.PacketContactGeometry.candidate_label_multiplicity
#print axioms MemoryProofs.PacketContactGeometry.flipped_count
#print axioms MemoryProofs.PacketContactGeometry.resonant_incidence
#print axioms MemoryProofs.PacketContactGeometry.resonant_overlap_degree
#print axioms MemoryProofs.PacketContactGeometry.all_axis_overlap_degree
#print axioms MemoryProofs.PacketContactGeometry.seed_mass
#print axioms MemoryProofs.PacketContactGeometry.integrated_ball_boundary
#print axioms MemoryProofs.PacketContactGeometry.integrated_resonant_boundary
#print axioms MemoryProofs.NativeCNOTSupport.bare_letter_local
#print axioms MemoryProofs.PacketHamiltonianVolterra.compare_flows
#print axioms MemoryProofs.PacketHamiltonianVolterra.cut_schedule_times
#print axioms MemoryProofs.PacketHamiltonianVolterra.cut_active
#print axioms MemoryProofs.PacketHamiltonianVolterra.schedule_truncation_integral
#print axioms MemoryProofs.NativeCNOTWork.Hardware.spin_dimension
#print axioms MemoryProofs.NativeCNOTWork.Hardware.check_count
#print axioms MemoryProofs.NativeCNOTWork.Hardware.actual_samples
#print axioms MemoryProofs.NativeCNOTWork.Hardware.drive_hermitian
#print axioms MemoryProofs.NativeCNOTWork.Hardware.finiteChip_joint
#print axioms MemoryProofs.NativeCNOTWork.Hardware.finiteChip_hermitian
#print axioms MemoryProofs.NativeCNOTWork.Hardware.finiteChip_drive_hermitian
#print axioms MemoryProofs.NativeCNOTWork.Hardware.finiteChip_total_hermitian
#print axioms MemoryProofs.NativeCNOTWork.Hardware.clean_trial_cost
#print axioms MemoryProofs.NativeCNOTWork.Hardware.native_orders
#print axioms MemoryProofs.NativeCNOTWork.Hardware.native_work_moment
#print axioms MemoryProofs.NativeCNOTWork.Hardware.finiteChip_X_unitary
#print axioms MemoryProofs.NativeCNOTWork.Hardware.finite_partition_pos
#print axioms MemoryProofs.NativeCNOTWork.Hardware.native_two_hold_collar
#print axioms MemoryProofs.PacketSpatialClosure.within_compl
#print axioms MemoryProofs.PacketSpatialClosure.norm_cut
#print axioms MemoryProofs.PacketSpatialClosure.layer_prune
#print axioms MemoryProofs.PacketSpatialClosure.layer_local
#print axioms MemoryProofs.PacketSpatialClosure.cut_local
#print axioms MemoryProofs.PacketSpatialClosure.exact_cone
#print axioms MemoryProofs.PacketSpatialClosure.dressed_shells
#print axioms MemoryProofs.PacketSpatialClosure.dressed_decomposition
#print axioms MemoryProofs.PacketSpatialClosure.norm_resonant_cut
#print axioms MemoryProofs.NativeCNOTWork.Hardware.finiteChip_exhaustion
#print axioms MemoryProofs.NativeCNOTWork.Hardware.native_clean_moment
#print axioms MemoryProofs.NativeCNOTWork.Hardware.spinHamiltonian_hermitian
#print axioms MemoryProofs.NativeCNOTWork.Hardware.shiftedBathZ_pos
#print axioms MemoryProofs.NativeCNOTWork.Hardware.native_shifted_partition
#print axioms MemoryProofs.NativeCNOTWork.Hardware.energyCollar_projector
#print axioms MemoryProofs.NativeCNOTWork.Hardware.native_pinned_collar
#print axioms MemoryProofs.NativeCNOTWork.Hardware.native_equilibrium_collar
#print axioms MemoryProofs.NativeCNOTWork.Hardware.native_prepared_two_hold
#print axioms MemoryProofs.PacketEnergyClosure.basis_local
#print axioms MemoryProofs.PacketEnergyClosure.relative_right_derivative
#print axioms MemoryProofs.PacketEnergyClosure.dressed_energy_transfer
#print axioms MemoryProofs.NativeStripSamples.coefficient
#print axioms MemoryProofs.NativeStripSamples.integrated
#print axioms MemoryProofs.NativeStripSamples.split_order_bound
#print axioms MemoryProofs.NativeStripSamples.native_sample_factor
#print axioms MemoryProofs.NativeStripSamples.native_bath_order
#print axioms MemoryProofs.NativeStripSamples.native_bath_majorant
#print axioms MemoryProofs.NativeStripSamples.native_sample_majorant
#print axioms MemoryProofs.NativeStripSamples.bath_labels
#print axioms MemoryProofs.NativeStripSamples.wick_labels
#print axioms MemoryProofs.NativeStripSamples.native_integrated
#print axioms MemoryProofs.NativeStripSamples.hardware_pinned_observable
#print axioms MemoryProofs.NativeStripSamples.hardware_collar_coefficient
#print axioms MemoryProofs.PacketMeshClosure.propagate_complete
#print axioms MemoryProofs.PacketMeshClosure.mesh_suffix_exact
#print axioms MemoryProofs.PacketMeshClosure.padded_length
#print axioms MemoryProofs.PacketMeshClosure.padded_suffix_exact
#print axioms MemoryProofs.PacketMeshClosure.suffix_duration
#print axioms MemoryProofs.PacketMeshClosure.preceding_length
#print axioms MemoryProofs.PacketMeshClosure.dressed_contacts
#print axioms MemoryProofs.PacketMeshClosure.generator_gap
#print axioms MemoryProofs.PacketMeshClosure.raw_budget
#print axioms MemoryProofs.PacketMeshClosure.preceding_member
#print axioms MemoryProofs.PacketMeshClosure.raw_local
#print axioms MemoryProofs.PacketMeshClosure.signed_incidence
#print axioms MemoryProofs.PacketMeshClosure.padded_suffix_layers
#print axioms MemoryProofs.PacketMeshClosure.actual_relative_derivative
#print axioms MemoryProofs.PacketEnergyClosure.dressed_flow_energy_transfer
#print axioms MemoryProofs.NativeStripSpin.gap_data
#print axioms MemoryProofs.NativeStripSpin.short_heat_gaps
#print axioms MemoryProofs.NativeStripSpin.shifted_short_trace
#print axioms MemoryProofs.NativeStripSpin.shifted_unrestricted_trace
#print axioms MemoryProofs.NativeStripSpin.lowest_eigenvalue_le_row
#print axioms MemoryProofs.NativeStripSpin.hardware_shifted_spin
#print axioms MemoryProofs.NativeStripCount.fixed_allocation_labels
#print axioms MemoryProofs.NativeStripCount.fixed_allocation_volumes
#print axioms MemoryProofs.NativeStripCount.total_order
#print axioms MemoryProofs.NativeStripClosure.native_strip_bounds
#print axioms MemoryProofs.NativeStripClosure.native_pinned_moment
#print axioms MemoryProofs.PacketProtocolPath.meshPath_start
#print axioms MemoryProofs.PacketProtocolPath.meshPath_unitary
#print axioms MemoryProofs.PacketProtocolPath.meshPath_continuous
#print axioms MemoryProofs.PacketProtocolPath.meshProduct_append
#print axioms MemoryProofs.PacketProtocolPath.meshPath_prefix
#print axioms MemoryProofs.PacketProtocolPath.meshPath_terminal
#print axioms MemoryProofs.PacketProtocolPath.locate
#print axioms MemoryProofs.PacketProtocolPath.meshPath_right
#print axioms MemoryProofs.PacketProtocolPath.physical_generator_at
#print axioms MemoryProofs.PacketProtocolPath.meshGenerator_hermitian
#print axioms MemoryProofs.PacketProtocolPath.meshPath_derivative_at
#print axioms MemoryProofs.PacketProtocolPath.phase_gap
#print axioms MemoryProofs.PacketProtocolPath.suffix_caps
#print axioms MemoryProofs.PacketProtocolPath.collision_energy_transfer
#print axioms MemoryProofs.PacketProtocolSubdivision.propagate_repeated
#print axioms MemoryProofs.PacketProtocolSubdivision.packet_mesh_duration
#print axioms MemoryProofs.PacketProtocolSubdivision.packet_mesh_steps
#print axioms MemoryProofs.PacketProtocolSubdivision.packet_mesh_length
#print axioms MemoryProofs.PacketProtocolSubdivision.packet_physical_path
#print axioms MemoryProofs.PacketProtocolSubdivision.packet_energy_transfer
#print axioms MemoryProofs.NativeOrbitCollar.exact_observable_quartic
#print axioms MemoryProofs.NativeOrbitCollar.exact_observable_bound
#print axioms MemoryProofs.NativeOrbitCollar.exists_ground
#print axioms MemoryProofs.NativeOrbitCollar.pinned_zero
#print axioms MemoryProofs.NativeOrbitCollar.pinned_hermitian
#print axioms MemoryProofs.NativeOrbitCollar.pinned_power
#print axioms MemoryProofs.NativeOrbitCollar.pinned_carrier_mass
#print axioms MemoryProofs.NativeOrbitCollar.native_observable_orbit
#print axioms MemoryProofs.PacketOrbitReturn.born_nonneg
#print axioms MemoryProofs.PacketOrbitReturn.born_mass
#print axioms MemoryProofs.PacketOrbitReturn.push_pureDensity
#print axioms MemoryProofs.PacketOrbitReturn.born_upper_band
#print axioms MemoryProofs.PacketOrbitReturn.packet_return
#print axioms MemoryProofs.PacketOrbitReturn.mixed_band_return
#print axioms MemoryProofs.PacketOrbitReturn.sharp_sectors_to_band
#print axioms MemoryProofs.PacketOrbitReturn.born_moment_trace
#print axioms MemoryProofs.PacketOrbitReturn.sharp_mesh_to_mixed_return
#print axioms MemoryProofs.PacketOrbitReturn.packet_band_return
#print axioms MemoryProofs.PacketOrbitReturn.born_within_of_rows
#print axioms MemoryProofs.PacketOrbitReturn.choose_return_tilt
#print axioms MemoryProofs.NativeCollarTransport.opnorm_le_sqrt_hs
#print axioms MemoryProofs.NativeCollarTransport.native_carrier_orbit
#print axioms MemoryProofs.NativeCollarTransport.native_static_hold_swap
#print axioms MemoryProofs.PacketThermalReturn.thermal_trace
#print axioms MemoryProofs.PacketThermalReturn.compress_charge
#print axioms MemoryProofs.PacketThermalReturn.mesh_charge
#print axioms MemoryProofs.PacketThermalReturn.mesh_loaded_charge
#print axioms MemoryProofs.PacketThermalReturn.loaded_mesh_moment
#print axioms MemoryProofs.PacketThermalReturn.thermal_state
#print axioms MemoryProofs.PacketThermalReturn.mixed_moment_transfer
#print axioms MemoryProofs.PacketThermalReturn.loaded_return_tail
#print axioms MemoryProofs.PacketThermalReturn.loaded_protocol_return
#print axioms MemoryProofs.NativeCollarTransport.native_carrier_mass_orbit
#print axioms MemoryProofs.DecodedHold.completed_safe_columns
#print axioms MemoryProofs.DecodedHold.site_twist_safe
#print axioms MemoryProofs.DecodedHold.decoded_carrier_mass
#print axioms MemoryProofs.DecodedHold.decoder_collar_field_mass
#print axioms MemoryProofs.DecodedHold.twist_identity
#print axioms MemoryProofs.DecodedHold.pauli_twist_safe
#print axioms MemoryProofs.DecodedHold.static_rate
#print axioms MemoryProofs.PacketCharge.lowering_sign
#print axioms MemoryProofs.PacketCharge.exchange_charge
#print axioms MemoryProofs.PacketCharge.private_spin_sign
#print axioms MemoryProofs.PacketCharge.private_exchange_charge
#print axioms MemoryProofs.PacketCharge.compress_centralizer
#print axioms MemoryProofs.PacketCharge.mesh_compress_centralizer
#print axioms MemoryProofs.PacketCharge.private_mesh_loaded_centralizer
#print axioms MemoryProofs.PacketCharge.syndrome_mask_factors
#print axioms MemoryProofs.PacketCharge.transfer_slices
#print axioms MemoryProofs.SyndromeEnergy.representative_budget
#print axioms MemoryProofs.SyndromeEnergy.low_energy_safe
#print axioms MemoryProofs.SyndromeEnergy.low_energy_word
#print axioms MemoryProofs.SyndromeEnergy.sound_static_rate
#print axioms MemoryProofs.SyndromeEnergy.extensive_margins
#print axioms MemoryProofs.PrivatePacket.positive_packet_slice
#print axioms MemoryProofs.PrivatePacket.zero_packet_slice
#print axioms MemoryProofs.PrivatePacket.positive_contact
#print axioms MemoryProofs.PrivatePacket.zero_contact
#print axioms MemoryProofs.PrivatePacket.contact_hermitian
#print axioms MemoryProofs.PrivatePacket.contact_sum_conserves
#print axioms MemoryProofs.PrivatePacket.packet_gibbs_product
#print axioms MemoryProofs.PrivatePacket.gibbs_weights
#print axioms MemoryProofs.PrivatePacket.zero_gibbs_weight
#print axioms MemoryProofs.PrivatePacket.contact_charge
#print axioms MemoryProofs.PrivatePacket.contact_private_flip
#print axioms MemoryProofs.PrivatePacket.diagonal_quadratic
#print axioms MemoryProofs.PrivatePacket.quadratic_contact_row
#print axioms MemoryProofs.PrivatePacket.thermal_quadratic_row
#print axioms MemoryProofs.PrivatePacket.logistic_contact_rate
#print axioms MemoryProofs.PrivatePacket.thermal_linear_zero
#print axioms MemoryProofs.PrivatePacket.thermal_clock_coefficient
#print axioms MemoryProofs.PrivatePacket.sharp_syndrome_clock
#print axioms MemoryProofs.DecodedCNOT.image_weight
#print axioms MemoryProofs.DecodedCNOT.image_letter
#print axioms MemoryProofs.DecodedCNOT.image_word
#print axioms MemoryProofs.DecodedCNOT.safe_gate_column
#print axioms MemoryProofs.DecodedCNOT.native_endpoint_safe
#print axioms MemoryProofs.DecodedCNOT.native_endpoint_transport
#print axioms MemoryProofs.DecodedCNOT.sound_endpoint_transport
#print axioms MemoryProofs.GaussianEndpoint.carrier_mass
#print axioms MemoryProofs.GaussianEndpoint.collar_carrier
#print axioms MemoryProofs.GaussianEndpoint.jointFrame_right
#print axioms MemoryProofs.GaussianEndpoint.jointFrame_collar
#print axioms MemoryProofs.GaussianEndpoint.finite_drive_endpoint
#print axioms MemoryProofs.GaussianEndpoint.finite_drive_in_frame
#print axioms MemoryProofs.GaussianEndpoint.native_gaussian_endpoint
#print axioms MemoryProofs.PacketRemainder.quadratic_remainder
#print axioms MemoryProofs.PacketRemainder.finite_angle_clock
#print axioms MemoryProofs.PacketRemainder.clean_free_cancels
#print axioms MemoryProofs.PacketRemainder.clean_collision_clock
#print axioms MemoryProofs.PacketRemainder.local_commutator
#print axioms MemoryProofs.PacketRemainder.local_third
#print axioms MemoryProofs.DecodedPulse.expanded_twist_safe
#print axioms MemoryProofs.DecodedPulse.moving_column_rate
#print axioms MemoryProofs.DecodedPulse.moving_displacement
#print axioms MemoryProofs.DecodedPulse.tensor_moving_generator
#print axioms MemoryProofs.DecodedPulse.gaussian_moving_generator
#print axioms MemoryProofs.PacketClockBridge.collision_weight_sum
#print axioms MemoryProofs.PacketClockBridge.compressed_readout
#print axioms MemoryProofs.PacketClockBridge.collision_contract
#print axioms MemoryProofs.PacketClockBridge.diagonal_iteration
#print axioms MemoryProofs.PacketClockBridge.reference_euler
#print axioms MemoryProofs.PacketClockBridge.local_reference_clock
#print axioms MemoryProofs.PacketClockBridge.repeated_clean_clock
#print axioms MemoryProofs.PacketClockBridge.clean_diagonal_closed
#print axioms MemoryProofs.LocalPauliExpansion.single_site_expansion
#print axioms MemoryProofs.LocalPauliExpansion.supported_expansion
#print axioms MemoryProofs.LocalPauliExpansion.native_short_expansion
#print axioms MemoryProofs.LocalPauliExpansion.moving_letter_safe
#print axioms MemoryProofs.LogisticSemigroup.rate_le_one
#print axioms MemoryProofs.LogisticSemigroup.generator_apply
#print axioms MemoryProofs.LogisticSemigroup.shift_bound
#print axioms MemoryProofs.LogisticSemigroup.clock_zero
#print axioms MemoryProofs.LogisticSemigroup.clock_add
#print axioms MemoryProofs.LogisticSemigroup.clock_derivative
#print axioms MemoryProofs.LogisticSemigroup.clock_contract
#print axioms MemoryProofs.LogisticSemigroup.logistic_balance
#print axioms MemoryProofs.LogisticSemigroup.physical_reference_comparison
#print axioms MemoryProofs.GaussianPinnedPulse.reservoir_carrier
#print axioms MemoryProofs.GaussianPinnedPulse.rotated_insertion
#print axioms MemoryProofs.GaussianPinnedPulse.native_moving_field_mass
#print axioms MemoryProofs.LogisticLocal.generator_local
#print axioms MemoryProofs.LogisticLocal.generator_square_local
#print axioms MemoryProofs.LogisticLocal.reference_local_euler
#print axioms MemoryProofs.LogisticLocal.css_local_moves
#print axioms MemoryProofs.LogisticLocal.css_reference_local_euler
#print axioms MemoryProofs.LogisticLocal.css_shell_generator_budget
#print axioms MemoryProofs.GaussianPinnedPulse.native_moving_label_mass
#print axioms MemoryProofs.DecodedMovingPath.actionFrame_adjoint
#print axioms MemoryProofs.DecodedMovingPath.actionFrame_carrier
#print axioms MemoryProofs.DecodedMovingPath.jointFrame_left
#print axioms MemoryProofs.DecodedMovingPath.actionFrame_tensor
#print axioms MemoryProofs.DecodedMovingPath.spinRateNorm_le
#print axioms MemoryProofs.DecodedMovingPath.nativePath_carrier
#print axioms MemoryProofs.DecodedMovingPath.spinLetter_norm_le
#print axioms MemoryProofs.DecodedMovingPath.nativePath_generator
#print axioms MemoryProofs.DecodedMovingPath.native_moving_displacement
#print axioms MemoryProofs.CSSPacketComparison.css_diagonal_closed
#print axioms MemoryProofs.CSSPacketComparison.physical_css_comparison
#print axioms MemoryProofs.DecodedMovingPath.nativeFrame_adjoint
#print axioms MemoryProofs.DecodedMovingPath.nativeFrame_carrier
#print axioms MemoryProofs.DecodedMovingPath.nativeFrame_gram
#print axioms MemoryProofs.DecodedMovingPath.nativeFrame_free_pulse
#print axioms MemoryProofs.DecodedMovingPath.nativeFrame_physical_pulse
#print axioms MemoryProofs.NativePulseChannel.native_gaussian_pulse_channel
#print axioms MemoryProofs.PacketSectorComparison.sector_lowering
#print axioms MemoryProofs.PacketSectorComparison.sector_contact
#print axioms MemoryProofs.PacketSectorComparison.sector_tensor_isometry
#print axioms MemoryProofs.PacketSectorComparison.sector_readout
#print axioms MemoryProofs.PacketSectorComparison.sector_local_third
#print axioms MemoryProofs.PacketSectorComparison.resonant_sector_third
#print axioms MemoryProofs.PacketSectorComparison.physical_css_comparison_local
#print axioms MemoryProofs.GaussianPinnedPulse.native_wait_label_mass
#print axioms MemoryProofs.DecodedMovingPath.nativeFrame_tensor
#print axioms MemoryProofs.NativeStaticWait.native_wait_displacement
#print axioms MemoryProofs.NativePulseChannel.store_from_defects
#print axioms MemoryProofs.NativePulseChannel.native_gaussian_pulse_defect
#print axioms MemoryProofs.NativePulseChannel.native_gaussian_store_channel
#print axioms MemoryProofs.LogisticShells.cutGenerator_apply
#print axioms MemoryProofs.LogisticShells.cutClock_contract
#print axioms MemoryProofs.LogisticShells.cutClock_supported
#print axioms MemoryProofs.LogisticShells.cutClock_exact
#print axioms MemoryProofs.LogisticShells.cutClock_defect
#print axioms MemoryProofs.LogisticShells.ball_mono
#print axioms MemoryProofs.LogisticShells.ball_card
#print axioms MemoryProofs.LogisticShells.ball_stabilizes
#print axioms MemoryProofs.LogisticShells.stable_closed
#print axioms MemoryProofs.LogisticShells.reference_shells
#print axioms MemoryProofs.LogisticShells.omittedBudget_boundary
#print axioms MemoryProofs.LogisticShells.reference_shells_from_boundary
#print axioms MemoryProofs.LogisticShells.reference_shells_uniform
#print axioms MemoryProofs.LogisticShells.css_shells_at_samples
#print axioms MemoryProofs.DecodedSpinRepresentation.readout_cptp
#print axioms MemoryProofs.DecodedSpinRepresentation.finite_representation
#print axioms MemoryProofs.NativeStoreLimit.cutoff_program
#print axioms MemoryProofs.NativeStoreLimit.cutoff_prepared
#print axioms MemoryProofs.NativeStoreLimit.cutoff_decoded
#print axioms MemoryProofs.NativeStoreLimit.native_gaussian_store_inherited
#print axioms MemoryProofs.LogisticInfluence.variation_le
#print axioms MemoryProofs.LogisticInfluence.translated_generator_bound
#print axioms MemoryProofs.LogisticInfluence.variation_volterra
#print axioms MemoryProofs.LogisticInfluence.omitted_variation
#print axioms MemoryProofs.LogisticInfluence.clock_boundary_decay
#print axioms MemoryProofs.LogisticInfluence.css_geometric_shells
#print axioms MemoryProofs.CSSClockClosure.physical_css_geometric_comparison
#print axioms MemoryProofs.PacketCheckReadout.weighted_projection_norm
#print axioms MemoryProofs.PacketCheckReadout.patternMask_herm
#print axioms MemoryProofs.PacketCheckReadout.patternMask_orthogonal
#print axioms MemoryProofs.PacketCheckReadout.patternMask_action
#print axioms MemoryProofs.PacketCheckReadout.local_readout_of_projectors
#print axioms MemoryProofs.PacketCheckReadout.projector_herm
#print axioms MemoryProofs.PacketCheckReadout.projector_orth
#print axioms MemoryProofs.PacketCheckReadout.projectors_commute
#print axioms MemoryProofs.PacketCheckReadout.projector_action
#print axioms MemoryProofs.CSSPhysicalReadout.css_readout_of_checks
#print axioms MemoryProofs.CSSPhysicalReadout.physical_css_comparison_of_checks
#print axioms MemoryProofs.PacketContactConstruction.aeval_action
#print axioms MemoryProofs.PacketContactConstruction.chipLift_apply
#print axioms MemoryProofs.PacketContactConstruction.polynomial_slice_action
#print axioms MemoryProofs.PacketContactConstruction.physical_contact_local
#print axioms MemoryProofs.PacketContactConstruction.physical_contact_action
#print axioms MemoryProofs.CSSPhysicalContacts.incident_drop
#print axioms MemoryProofs.CSSPhysicalContacts.incident_drop_mem
#print axioms MemoryProofs.CSSPhysicalContacts.incident_hamiltonian_local
#print axioms MemoryProofs.CSSPhysicalContacts.incident_hamiltonian_action
#print axioms MemoryProofs.CSSPhysicalContacts.css_contact_spec
#print axioms MemoryProofs.CSSPhysicalContacts.physical_css_comparison_of_local_contacts
#print axioms MemoryProofs.LogisticLocal.checkBit_add
#print axioms MemoryProofs.LogisticLocal.penalty_sum
#print axioms MemoryProofs.PacketContactNorm.signed_eigenvalue_mem
#print axioms MemoryProofs.PacketContactNorm.check_selector_norm
#print axioms MemoryProofs.PacketContactNorm.tensor_anticommute_at
#print axioms MemoryProofs.PacketContactNorm.incident_difference
#print axioms MemoryProofs.PacketContactNorm.contact_norm_of_selector
#print axioms MemoryProofs.PacketContactNorm.twice_coupling_scale_le
#print axioms MemoryProofs.PacketContactNorm.packet_component_norm
#print axioms MemoryProofs.CSSContactBounds.css_contact_norm
#print axioms MemoryProofs.CSSContactBounds.physical_css_comparison_with_unit_packets
#print axioms MemoryProofs.CSSPauliChecks.spin_herm
#print axioms MemoryProofs.CSSPauliChecks.spin_square
#print axioms MemoryProofs.CSSPauliChecks.spin_anticommute
#print axioms MemoryProofs.CSSPauliChecks.row_column
#print axioms MemoryProofs.CSSPauliChecks.changed_iff
#print axioms MemoryProofs.CSSPauliChecks.chip_mem_patch
#print axioms MemoryProofs.CSSPauliChecks.check_herm
#print axioms MemoryProofs.CSSPauliChecks.check_square
#print axioms MemoryProofs.CSSPauliChecks.check_local
#print axioms MemoryProofs.CSSPauliChecks.flipped_factor_anticommute
#print axioms MemoryProofs.CSSPauliChecks.opposite_axis_comm
#print axioms MemoryProofs.CSSPauliChecks.checks_comm
#print axioms MemoryProofs.CSSPauliComparison.proposal_degree
#print axioms MemoryProofs.CSSPauliComparison.changed_degree
#print axioms MemoryProofs.CSSPauliComparison.physical_css_comparison_of_rows
#print axioms MemoryProofs.PacketOperatorClock.compress_norm
#print axioms MemoryProofs.PacketOperatorClock.packetStep_contract
#print axioms MemoryProofs.PacketOperatorClock.expect_difference_le
#print axioms MemoryProofs.PacketLogicalRate.compress_contact_square
#print axioms MemoryProofs.PacketLogicalRate.operator_quadratic_clock
#print axioms MemoryProofs.PacketLogicalClock.readout_norm
#print axioms MemoryProofs.PacketLogicalClock.operator_collision_clock
#print axioms MemoryProofs.PacketLogicalClock.repeated_operator_clock
#print axioms MemoryProofs.CSSLogicalComparison.readout_all_columns
#print axioms MemoryProofs.CSSLogicalComparison.physical_css_operator_comparison
#print axioms MemoryProofs.PrivatePacket.packet_marginal
#print axioms MemoryProofs.PacketRemainder.quadratic_formula
#print axioms MemoryProofs.CSSJointBasis.tensor_split
#print axioms MemoryProofs.CSSJointBasis.chip_action
#print axioms MemoryProofs.CSSJointBasis.packet_action
#print axioms MemoryProofs.CSSJointBasis.joint_iso
#print axioms MemoryProofs.CSSJointBasis.joint_onto
#print axioms MemoryProofs.CSSJointBasis.lift_chip_site
#print axioms MemoryProofs.CSSJointBasis.lift_packet_site
#print axioms MemoryProofs.CSSJointBasis.lift_check
#print axioms MemoryProofs.CSSJointBasis.evolution_action
#print axioms MemoryProofs.CSSDecodedPauli.raw_herm
#print axioms MemoryProofs.CSSDecodedPauli.raw_square
#print axioms MemoryProofs.CSSDecodedPauli.check_pauli_sign
#print axioms MemoryProofs.CSSDecodedPauli.decoded_herm
#print axioms MemoryProofs.CSSDecodedPauli.decoded_unitary
#print axioms MemoryProofs.CSSDecodedPauli.decoded_action
#print axioms MemoryProofs.CSSDecodedPauli.decoded_shift
#print axioms MemoryProofs.CSSPhysicalContacts.incident_hamiltonian_action_labeled
#print axioms MemoryProofs.CSSPhysicalContacts.css_contact_spec_labeled
#print axioms MemoryProofs.CSSNativeLogicalClock.native_bare_action
#print axioms MemoryProofs.CSSNativeLogicalClock.native_logical_clock
#print axioms MemoryProofs.CSSPacketFrequencies.gap_parity_list
#print axioms MemoryProofs.CSSPacketFrequencies.gap_mem
#print axioms MemoryProofs.CSSPacketFrequencies.frequency_nonneg
#print axioms MemoryProofs.CSSPacketFrequencies.frequency_count
#print axioms MemoryProofs.CSSPacketFrequencies.label_nonneg
#print axioms MemoryProofs.CSSPacketFrequencies.label_unique
#print axioms MemoryProofs.CSSPacketFrequencies.multiplicity
#print axioms MemoryProofs.CSSPacketFrequencies.register_card
#print axioms MemoryProofs.CSSPacketFrequencies.canonical_contact_local
#print axioms MemoryProofs.CSSPacketFrequencies.canonical_overlap_degree
#print axioms MemoryProofs.CSSPacketFrequencies.canonical_native_clock
#print axioms MemoryProofs.PacketContactNorm.preserve_eigenvector
#print axioms MemoryProofs.PacketContactNorm.joint_sign_vector
#print axioms MemoryProofs.CheckEigenbasis.joint_basis
#print axioms MemoryProofs.CSSSyndromeBasis.z_check_diagonal
#print axioms MemoryProofs.CSSSyndromeBasis.realizable_signs
#print axioms MemoryProofs.CSSSyndromeBasis.complete_basis
#print axioms MemoryProofs.CSSSyndromeBasis.clock_from_rows
#print axioms MemoryProofs.FreshPacketStream.product_probability
#print axioms MemoryProofs.FreshPacketStream.two_packet_step
#print axioms MemoryProofs.FreshPacketStream.compose_unitary
#print axioms MemoryProofs.FreshPacketStream.stream_step
#print axioms MemoryProofs.FreshPacketStream.stream_unitary
#print axioms MemoryProofs.FreshPacketStream.stream_expect
#print axioms MemoryProofs.CSSClockMean.energyError_nonneg
#print axioms MemoryProofs.CSSClockMean.check_count_le
#print axioms MemoryProofs.CSSClockMean.cleanCollision_unitary
#print axioms MemoryProofs.CSSClockMean.stream_energy_comparison
#print axioms MemoryProofs.CSSClockMean.stream_energy_mean
#print axioms MemoryProofs.CSSClockMean.band_reference_mean
#print axioms MemoryProofs.CSSClockMean.stream_energy_mean_from_band
#print axioms MemoryProofs.CSSClockMean.colored_moment_of_mean
#print axioms MemoryProofs.CSSClockMean.stream_mesh_moment_from_band
#print axioms MemoryProofs.PacketStreamSchedule.liftFirst_apply
#print axioms MemoryProofs.PacketStreamSchedule.liftTail_apply
#print axioms MemoryProofs.PacketStreamSchedule.compose_eq
#print axioms MemoryProofs.PacketStreamSchedule.map_evolution
#print axioms MemoryProofs.PacketStreamSchedule.map_propagate
#print axioms MemoryProofs.PacketStreamSchedule.map_physicalEndpoint
#print axioms MemoryProofs.PacketStreamSchedule.map_step
#print axioms MemoryProofs.PacketStreamSchedule.map_meshProduct
#print axioms MemoryProofs.PacketStreamSchedule.liftPhase_zero
#print axioms MemoryProofs.PacketStreamSchedule.liftPhase_succ
#print axioms MemoryProofs.PacketStreamSchedule.stream_eq_product
#print axioms MemoryProofs.PacketStreamSchedule.propagate_phases
#print axioms MemoryProofs.PacketStreamSchedule.duration_packets
#print axioms MemoryProofs.PacketStreamSchedule.packets_phase
#print axioms MemoryProofs.PacketStreamSchedule.physical_endpoint
#print axioms MemoryProofs.PacketStreamSchedule.mesh_endpoint
#print axioms MemoryProofs.PacketQubitStream.liftPhase_entry
#print axioms MemoryProofs.PacketQubitStream.liftPhase_chip
#print axioms MemoryProofs.PacketQubitStream.stream_chip_conj
#print axioms MemoryProofs.PacketQubitStream.nativeLift_site
#print axioms MemoryProofs.PacketQubitStream.nativeLift_local
#print axioms MemoryProofs.PacketQubitStream.native_physical_endpoint
#print axioms MemoryProofs.PacketQubitStream.native_mesh_endpoint
#print axioms MemoryProofs.PacketQubitStream.qubitReindex_adjoint
#print axioms MemoryProofs.PacketQubitStream.qubitReindex_expect
#print axioms MemoryProofs.CSSPacketSchedule.sum_terms
#print axioms MemoryProofs.CSSPacketSchedule.term_local
#print axioms MemoryProofs.CSSPacketSchedule.native_term_local
#print axioms MemoryProofs.CSSPacketSchedule.schedule_blocks_disjoint
#print axioms MemoryProofs.CSSPacketSchedule.clean_schedule_endpoint
#print axioms MemoryProofs.CSSPacketSchedule.chip_energy_basis
#print axioms MemoryProofs.CSSPacketSchedule.clean_schedule_loaded_mean
#print axioms MemoryProofs.CSSPacketSchedule.clean_schedule_mean_from_band
#print axioms MemoryProofs.LogisticReturn.gibbs_domination
#print axioms MemoryProofs.LogisticDirichlet.dirichlet_from_drift
#print axioms MemoryProofs.LogisticDictionary.choose_drift
#print axioms MemoryProofs.LogisticPaths.path_comparison
#print axioms MemoryProofs.LogisticKilled.killed_survival
#print axioms MemoryProofs.LogisticEndpoint.endpoint_tail
#print axioms MemoryProofs.PacketReferenceSlack.gap_from_dictionary
#print axioms MemoryProofs.PacketReferenceSlack.scaled_endpoint
#print axioms MemoryProofs.CSSReferenceMean.reference_mean_from_dictionary
#print axioms MemoryProofs.PacketNativeDisorder.native_disordered_endpoint
#print axioms MemoryProofs.PacketStreamCharge.mesh_stream_charge
#print axioms MemoryProofs.CSSMeshCharge.stream_sector_charge
#print axioms MemoryProofs.CSSResonantCoordinates.native_mesh_in_basis
#print axioms MemoryProofs.CSSResonantCoordinates.native_disordered_in_basis
#print axioms MemoryProofs.CSSResonantCoordinates.native_check_local
#print axioms MemoryProofs.PacketFlatThermal.compressed_reindex
#print axioms MemoryProofs.PacketFlatThermal.thermalCompress_chip_push
#print axioms MemoryProofs.PacketMeshCones.pull_mesh_support
#print axioms MemoryProofs.PacketColoring.color_neighborhoods
#print axioms MemoryProofs.PacketProductCones.compress_word
#print axioms MemoryProofs.PacketProductCones.compress_supported
#print axioms MemoryProofs.PacketOutcomeRows.within_color_in_basis
#print axioms MemoryProofs.PacketSharpDecoder.effect_scalar
#print axioms MemoryProofs.CSSHoldReturn.loaded_mesh_from_sharp
#print axioms MemoryProofs.CSSHoldClock.native_hold_from_clock
#print axioms MemoryProofs.CSSHoldCones.native_colored_cones
#print axioms MemoryProofs.CSSConePauli.compressed_patch_scalar
#print axioms MemoryProofs.CSSHoldOutcomes.actual_effect_scalar
#print axioms MemoryProofs.CSSHoldOutcomes.native_within_color
#print axioms MemoryProofs.CSSHoldOutcomes.native_hold_from_geometry
#print axioms MemoryProofs.CSSHoldTransfer.native_energy_transfer
#print axioms MemoryProofs.CSSHoldClosure.native_return
#print axioms MemoryProofs.PacketCleanCollar.prefix_domination
#print axioms MemoryProofs.PacketCleanCollar.prefix_moment
#print axioms MemoryProofs.PacketMeshPrefix.energy_at_time
#print axioms MemoryProofs.PacketHoldPrefix.packet_energy_at_time
#print axioms MemoryProofs.CSSHoldTransfer.native_energy_at_time
#print axioms MemoryProofs.CSSMeshEnergy.stationary_prefix
#print axioms MemoryProofs.CSSMeshEnergy.physical_prefix_collar
#print axioms MemoryProofs.CSSSyndromeCount.label_onto
#print axioms MemoryProofs.CSSSyndromeCount.syndrome_entropy
#print axioms MemoryProofs.CSSSyndromeCount.reference_mean_from_dictionary
#print axioms MemoryProofs.PacketMargins.uniform_collar
#print axioms MemoryProofs.PacketSwap.flow_move
#print axioms MemoryProofs.PacketSwap.flow_collar
#print axioms MemoryProofs.PacketRestart.normalized_projection_close
#print axioms MemoryProofs.PacketRestart.telescope_restart
#print axioms MemoryProofs.PacketRestart.exponential_circuit_bound
#print axioms MemoryProofs.PacketWork.rectangular_resonant_work
#print axioms MemoryProofs.PacketSharpBand.root_with_residue
#print axioms MemoryProofs.PacketBarePulse.moving_energy_moment
#print axioms MemoryProofs.PacketGateEnergy.ideal_gate_tilt
#print axioms MemoryProofs.PacketGateEnergy.ideal_gate_moment
#print axioms MemoryProofs.PacketPulseEndpoint.endpoint_energy_tail
#print axioms MemoryProofs.PacketRestartBand.restart_column
#print axioms MemoryProofs.PacketRestartBand.normalize_column
#print axioms MemoryProofs.PacketSwapExtraction.column_from_swap
#print axioms MemoryProofs.PacketRestartClose.restart_from_swap
#print axioms MemoryProofs.PacketRestartClose.round_from_swap
#print axioms MemoryProofs.PacketBandModes.eigenfunction
#print axioms MemoryProofs.PacketDecodedSupport.local_twist_safe
#print axioms MemoryProofs.PacketDecodedSupport.physical_schedule_twist
#print axioms MemoryProofs.PacketProbability.upper_band_amplitude
#print axioms MemoryProofs.PacketProbability.lifted_band_amplitude
#print axioms MemoryProofs.PacketProbability.schedule_twist_from_tail
#print axioms MemoryProofs.PacketFreshColumn.marginal_fresh
#print axioms MemoryProofs.PacketFreshColumn.probability_from_mixed
#print axioms MemoryProofs.PacketBareSwap.moving_and_endpoint
#print axioms MemoryProofs.CSSPacketGeometry.one_packet_geometry
#print axioms MemoryProofs.CSSPacketGeometry.canonical_blocks
#print axioms MemoryProofs.CSSPacketGeometry.phase_raw_seed
#print axioms MemoryProofs.PacketDensityChoice.choose_mesh_disorder
#print axioms MemoryProofs.PacketDensityChoice.choose_tilt
#print axioms MemoryProofs.PacketDensityChoice.reference_slack
#print axioms MemoryProofs.PacketRectangularPulse.moving_energy_moment
#print axioms MemoryProofs.PacketRectangularPulse.moving_band_tail
#print axioms MemoryProofs.PacketCarrierBand.band_amplitude
#print axioms MemoryProofs.PacketPulseCertified.bare_swap_from_energy
#print axioms MemoryProofs.PacketPulseCertified.bare_endpoint_from_energy
#print axioms MemoryProofs.PacketKilledKernel.block_survival
#print axioms MemoryProofs.PacketKilledKernel.logarithmic_escape
#print axioms MemoryProofs.CSSFaceCharacters.compensated_face_energy
#print axioms MemoryProofs.CSSFaceCharacters.clearing_face
#print axioms MemoryProofs.CSSCylinderResidual.residual_lift
#print axioms MemoryProofs.CSSCylinderResidual.corrected_contraction
#print axioms MemoryProofs.PacketFreshWarm.loaded_warm_tail
#print axioms MemoryProofs.PacketCircuitRounds.circuit_from_swaps
#print axioms MemoryProofs.CSSHoldLoaded.physical_return_on_loaded_carrier
#print axioms MemoryProofs.PacketCollarAlignment.common_energy_density
#print axioms MemoryProofs.CSSDictionaryWords.reference_mean_from_pauli_words
#print axioms MemoryProofs.CSSPacketStrength.native_term_norm
#print axioms MemoryProofs.PacketIntegerTail.degree_42
#print axioms MemoryProofs.PacketIntegerTail.squared_modulus_padding
#print axioms MemoryProofs.CSSHoldFromRows.native_return_from_rows
#print axioms MemoryProofs.PacketUniformRounds.circuit_from_exponential_collars
#print axioms MemoryProofs.PacketNonresonantSpin.pair_creation_obstruction
#print axioms MemoryProofs.PacketSmoothPhase.centered_arc
#print axioms MemoryProofs.PacketSmoothPhase.smooth_transition_floor
#print axioms MemoryProofs.PacketPoleResidue.pole_norm
#print axioms MemoryProofs.PacketNativeFields.chip_field_extension
#print axioms MemoryProofs.CSSSoundBand.closed_energy_safe
#print axioms MemoryProofs.CSSSoundBand.admissible_extensive_bands
#print axioms MemoryProofs.CSSDecoderOrbit.sectorFrame_right
#print axioms MemoryProofs.CSSDecoderOrbit.syndrome_order
#print axioms MemoryProofs.CSSDecoderOrbit.decoder_unitary
#print axioms MemoryProofs.CSSDecoderOrbit.minimum_words_cost
#print axioms MemoryProofs.CSSDecoderOrbit.minimum_decoder_corrects
#print axioms MemoryProofs.CSSDecoderOrbit.decoder_energy
#print axioms MemoryProofs.CSSLogicalCNOT.exact_coset_action
#print axioms MemoryProofs.CSSLogicalCNOT.logical_gate_unit
#print axioms MemoryProofs.PacketSmoothRemainder.ordered_envelope
#print axioms MemoryProofs.PacketSmoothRemainder.first_order_remainder
#print axioms MemoryProofs.PacketSmoothRemainder.smooth_pair_creation
#print axioms MemoryProofs.CSSDescentPacking.core_count
#print axioms MemoryProofs.CSSDescentPacking.descent_count_from_fibers
#print axioms MemoryProofs.CSSDescentPacking.mixed_dictionary_count
#print axioms MemoryProofs.CSSPulseChart.actual_pauli
#print axioms MemoryProofs.CSSPulseChart.check_support
#print axioms MemoryProofs.CSSPulseChart.decoder_lift_coordinates
#print axioms MemoryProofs.CSSPulseChart.decoder_lift_unitary
#print axioms MemoryProofs.CSSPulseChart.decoded_pauli
#print axioms MemoryProofs.CSSPairedEnergy.actual_x_check
#print axioms MemoryProofs.CSSPairedEnergy.actual_z_check
#print axioms MemoryProofs.CSSPairedEnergy.paired_orth
#print axioms MemoryProofs.CSSPairedEnergy.seeds_orth
#print axioms MemoryProofs.CSSPairedEnergy.paired_energy
#print axioms MemoryProofs.CSSIdealGateSector.scalar_support
#print axioms MemoryProofs.CSSIdealGateSector.encoded_gate_from_energy
#print axioms MemoryProofs.CSSIdealGateSector.occupied_energy_zero_iff
#print axioms MemoryProofs.CSSIdealGateSector.encode_on_constructed_decoder
#print axioms MemoryProofs.CSSIdealGateSector.encode_on_paired_decoder
#print axioms MemoryProofs.PacketIntegerReplayBounds.lowerUpdate_sound
#print axioms MemoryProofs.PacketIntegerReplayBounds.failure_interval
#print axioms MemoryProofs.PacketIntegerReplayBounds.diamond_interval
#print axioms MemoryProofs.CSSQuotientBasis.label_on_zero
#print axioms MemoryProofs.CSSQuotientBasis.stabilizer_label
#print axioms MemoryProofs.CSSQuotientBasis.physical_action
#print axioms MemoryProofs.CSSQuotientBasis.fiber_count
#print axioms MemoryProofs.CSSQuotientBasis.orthonormal_columns
#print axioms MemoryProofs.CSSQuotientBasis.stabilizer_gauge
#print axioms MemoryProofs.CSSQuotientBasis.ground_span
#print axioms MemoryProofs.CSSQuotientBasis.orbit_normalization
#print axioms MemoryProofs.PacketFixedSchedule.fixed_packet_count
#print axioms MemoryProofs.PacketFixedSchedule.fixed_remainder_budget
#print axioms MemoryProofs.PacketFixedSchedule.polynomial_depth
#print axioms MemoryProofs.PacketReplayHamiltonian.pair_hermitian
#print axioms MemoryProofs.PacketReplayHamiltonian.pair_norm
#print axioms MemoryProofs.PacketReplayHamiltonian.actual_pair_taylor
#print axioms MemoryProofs.PacketReplayHamiltonian.actual_pair_lower
#print axioms MemoryProofs.PacketControlStability.unitary_change
#print axioms MemoryProofs.PacketControlStability.centered_checks
#print axioms MemoryProofs.PacketControlStability.phase_shift
#print axioms MemoryProofs.PacketControlStability.actual_control_pulse
#print axioms MemoryProofs.PacketControlStability.actual_control_hold
#print axioms MemoryProofs.PacketControlStability.reduced_phase
#print axioms MemoryProofs.PacketControlStability.microscopic_comparison
#print axioms MemoryProofs.PacketControlStability.integer_allowance
#print axioms MemoryProofs.PacketLogicalBitFlips.reference_distance
#print axioms MemoryProofs.PacketFourSpinDecode.corrected_logical_mask
#print axioms MemoryProofs.PacketFourSpinDecode.replay_decoder_correct
#print axioms MemoryProofs.PacketFourSpinDecode.packed_cnot
#print axioms MemoryProofs.CSSSheafMixing.indicator_mixing
#print axioms MemoryProofs.CSSSheafMixing.core_count_from_walk
#print axioms MemoryProofs.CSSSheafMixing.degree_three_recursion
#print axioms MemoryProofs.CSSSheafMixing.sum_with_exceptions
#print axioms MemoryProofs.CSSSheafMixing.partition_mixing
#print axioms MemoryProofs.CSSFinitePerturbation.finite_inverse
#print axioms MemoryProofs.CSSFinitePerturbation.perturb_contraction
#print axioms MemoryProofs.CSSFinitePerturbation.nilpotent_by_grading
#print axioms MemoryProofs.CSSFinitePerturbation.chain_maps_from_contraction
#print axioms MemoryProofs.CSSFinitePerturbation.transfer_flag_homotopy
#print axioms MemoryProofs.CSSCongruenceLift.compose_tables
#print axioms MemoryProofs.CSSCongruenceLift.lifted_chain
#print axioms MemoryProofs.CSSCongruenceLift.row_width
#print axioms MemoryProofs.CSSCongruenceLift.column_degree
#print axioms MemoryProofs.PacketPairOrbit.block_hamiltonian
#print axioms MemoryProofs.PacketPairOrbit.actual_pair_entries
#print axioms MemoryProofs.PacketPairOrbit.actual_pair_flip
#print axioms MemoryProofs.PacketPairOrbit.replay_pair_indices
#print axioms MemoryProofs.PacketPairOrbit.thermal_pair_lower
#print axioms MemoryProofs.PacketSmoothExample.area
#print axioms MemoryProofs.PacketSmoothExample.sine_squared_pair_creation
#print axioms MemoryProofs.ThermalHolder.split_gap
#print axioms MemoryProofs.ThermalHolder.thermal_holder
#print axioms MemoryProofs.ThermalHolder.normalized_pinned
#print axioms MemoryProofs.CSSStaticHardware.insertion_norm
#print axioms MemoryProofs.CSSStaticHardware.insertion_support
#print axioms MemoryProofs.CSSStaticHardware.support_count
#print axioms MemoryProofs.CSSStaticHardware.degree_count
#print axioms MemoryProofs.CSSStaticHardware.diagonalize
#print axioms MemoryProofs.CSSStaticHardware.total_energy
#print axioms MemoryProofs.CSSStaticHardware.zero_column
#print axioms MemoryProofs.CSSStaticStore.match_energy
#print axioms MemoryProofs.CSSStaticStore.clean_column
#print axioms MemoryProofs.CSSStaticStore.inherited_from_rows
#print axioms MemoryProofs.BoundedThermalStrip.joined
#print axioms MemoryProofs.BoundedThermalStrip.ordered_sample
#print axioms MemoryProofs.BoundedThermalStrip.pinned_sample
#print axioms MemoryProofs.CSSFlagContraction.perturbed
#print axioms MemoryProofs.CSSFlagContraction.Data.contract
#print axioms MemoryProofs.CSSAnchorSplit.dual_section
#print axioms MemoryProofs.CSSAnchorSplit.kernel_coordinates
#print axioms MemoryProofs.CSSAnchorSplit.vertical_exists
#print axioms MemoryProofs.CSSAnchorSplit.vertical_matrix
#print axioms MemoryProofs.CSSProjectiveStalk.homogeneous
#print axioms MemoryProofs.CSSProjectiveStalk.infinity
#print axioms MemoryProofs.CSSProjectiveStalk.injective
#print axioms MemoryProofs.CSSProjectiveStalk.degrees
#print axioms MemoryProofs.CSSProjectiveStalk.endpoint_character
#print axioms MemoryProofs.CSSProjectiveStalk.anchor_differential
#print axioms MemoryProofs.CSSProjectiveStalk.annihilator
#print axioms MemoryProofs.CSSProjectiveStalk.endpoints
#print axioms MemoryProofs.CSSBinaryDistance.normal_form
#print axioms MemoryProofs.CSSBinaryDistance.discrepancy
#print axioms MemoryProofs.CSSBinaryDistance.paired_distance
#print axioms MemoryProofs.CSSBinaryDistance.paired_sound
#print axioms MemoryProofs.CSSQuotientChecks.face_square
#print axioms MemoryProofs.CSSQuotientChecks.lift_from_stars
#print axioms MemoryProofs.CSSQuotientChecks.binary_mul
#print axioms MemoryProofs.CSSQuotientChecks.binary_orth
#print axioms MemoryProofs.CSSQuotientChecks.binary_width
#print axioms MemoryProofs.CSSQuotientChecks.binary_degree
#print axioms MemoryProofs.CSSQuotientChecks.quotient_rows
#print axioms MemoryProofs.CSSStalkAction.equivariant
#print axioms MemoryProofs.CSSStalkAction.chart_comp
#print axioms MemoryProofs.CSSStalkAction.chart_inverse
#print axioms MemoryProofs.CSSStalkAction.permutation
#print axioms MemoryProofs.CSSStalkAction.incident_action
#print axioms MemoryProofs.CSSStalkAction.intertwined
#print axioms MemoryProofs.CSSStalkAction.inverse_action
#print axioms MemoryProofs.CSSStalkAction.dual_transport
#print axioms MemoryProofs.CSSIncidenceWalk.parity_bound
#print axioms MemoryProofs.CSSIncidenceWalk.incidence_estimate
#print axioms MemoryProofs.CSSIncidenceWalk.support_walk
#print axioms MemoryProofs.CSSAnchorSplit.vertical_graded_exists
#print axioms MemoryProofs.CSSFlagGeometry.restrict_mul
#print axioms MemoryProofs.CSSFlagGeometry.flag_differentials
#print axioms MemoryProofs.CSSFlagGeometry.induced
#print axioms MemoryProofs.CSSFlagGeometry.tensor_grading
#print axioms MemoryProofs.CSSFlagGeometry.interval_graded
#print axioms MemoryProofs.CSSFlagGeometry.cube_graded
#print axioms MemoryProofs.CSSFlagGeometry.assembled_maps
#print axioms MemoryProofs.CSSFlagGeometry.vertical_grading
#print axioms MemoryProofs.BoundedBathWork.allowed_field
#print axioms MemoryProofs.BoundedBathWork.word_cap
#print axioms MemoryProofs.BoundedBathWork.slide
#print axioms MemoryProofs.BoundedBathWork.bath_trace_cap
#print axioms MemoryProofs.BoundedBathWork.split_word
#print axioms MemoryProofs.BoundedBathWork.split_sample
#print axioms MemoryProofs.BoundedBathWork.merge_rates
#print axioms MemoryProofs.BoundedCNOTWork.actual_samples
#print axioms MemoryProofs.BoundedCNOTWork.joint
#print axioms MemoryProofs.BoundedCNOTWork.hermitian
#print axioms MemoryProofs.BoundedCNOTWork.trial_cost
#print axioms MemoryProofs.BoundedCNOTWork.rate_budget
#print axioms MemoryProofs.BoundedCNOTWork.work_moment
#print axioms MemoryProofs.BoundedCNOTWork.two_hold_collar
#print axioms MemoryProofs.BoundedStrip.strip_split
#print axioms MemoryProofs.BoundedStrip.bath_cap
#print axioms MemoryProofs.BoundedStrip.tilt
#print axioms MemoryProofs.BoundedStrip.shifted_lower
#print axioms MemoryProofs.BoundedStrip.sampled
#print axioms MemoryProofs.BoundedStrip.series
#print axioms MemoryProofs.BoundedStrip.equilibrium_tail
#print axioms MemoryProofs.BoundedStrip.pinned
#print axioms MemoryProofs.BoundedStrip.joint_tail
#print axioms MemoryProofs.BoundedClean.branch
#print axioms MemoryProofs.BoundedClean.forward_word
#print axioms MemoryProofs.BoundedClean.reverse_word
#print axioms MemoryProofs.BoundedClean.bare_allowed
#print axioms MemoryProofs.BoundedClean.forward_bound
#print axioms MemoryProofs.BoundedClean.reverse_bound
#print axioms MemoryProofs.BoundedClean.clean_moment
#print axioms MemoryProofs.BoundedClean.ground_column
#print axioms MemoryProofs.BoundedClean.protected_collar
#print axioms MemoryProofs.BoundedCarrier.root_square
#print axioms MemoryProofs.BoundedCarrier.orbit
#print axioms MemoryProofs.BoundedCarrier.all_stages
#print axioms MemoryProofs.BoundedCarrier.from_rows
#print axioms MemoryProofs.BoundedStore.bathPath_generator
#print axioms MemoryProofs.BoundedStore.bathFrame_physical_pulse
#print axioms MemoryProofs.BoundedStore.carrier_pin
#print axioms MemoryProofs.BoundedStore.hold_defect
#print axioms MemoryProofs.BoundedStore.moving_defect
#print axioms MemoryProofs.BoundedStore.endpoint_defect
#print axioms MemoryProofs.BoundedStore.pulse_defect
#print axioms MemoryProofs.BoundedStore.store_channel
#print axioms MemoryProofs.CSSBoundedStore.root_trace
#print axioms MemoryProofs.CSSBoundedStore.extensive
#print axioms MemoryProofs.CSSBoundedStore.channel_from_rows

/- Keep the finite class A channel connected to the physical estimates.
An import alone must not satisfy these checks. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root := `MemoryProofs.CSSBoundedStore.channel_from_rows
  let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
  let required := [
    `MemoryProofs.CSSStaticHardware.diagonalize,
    `MemoryProofs.CSSDecoderOrbit.minimum_decoder_corrects,
    `MemoryProofs.NativeCNOTSupport.spin_endpoint_weighted,
    `MemoryProofs.NativeCNOTSupport.pulse_support,
    `MemoryProofs.BoundedBathWork.bath_trace_cap,
    `MemoryProofs.BoundedBathWork.split_sample,
    `MemoryProofs.BoundedCNOTWork.trial_cost,
    `MemoryProofs.NativeWorkSum.bounded_petz,
    `MemoryProofs.BoundedCNOTWork.work_moment,
    `MemoryProofs.ThermalHolder.thermal_holder,
    `MemoryProofs.NativeStripSpin.hardware_shifted_spin,
    `MemoryProofs.BoundedStrip.equilibrium_tail,
    `MemoryProofs.BoundedClean.clean_moment,
    `MemoryProofs.PurifiedCollar.pin_after,
    `MemoryProofs.BoundedCarrier.all_stages,
    `MemoryProofs.BoundedStore.hold_defect,
    `MemoryProofs.BoundedStore.moving_defect,
    `MemoryProofs.BoundedStore.endpoint_defect,
    `MemoryProofs.BoundedStore.store_channel,
    `MemoryProofs.CSSBoundedStore.extensive]
  for n in required do
    unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
  for n in [`MemoryProofs.NativeCNOTWork.Hardware.native_work_moment,
      `MemoryProofs.NativeStripClosure.native_pinned_moment,
      `MemoryProofs.CSSStaticStore.inherited_from_rows] do
    if deps.visited.contains n then throwError "Unexpected Gaussian estimate {n}"
  logInfo m!"Class A channel verified {required.length} proof dependencies, axioms {deps.axioms}."
#print axioms MemoryProofs.BathRows.Stable.mul
#print axioms MemoryProofs.BathRows.Stable.iterate
#print axioms MemoryProofs.BathRows.Regular.mul
#print axioms MemoryProofs.BathRows.Regular.limit
#print axioms MemoryProofs.BathDyson.orbit
#print axioms MemoryProofs.BathDyson.system_regular
#print axioms MemoryProofs.BathDyson.tensor_bound
#print axioms MemoryProofs.NormalBath.Model.finite_low
#print axioms MemoryProofs.NormalBath.Model.reach
#print axioms MemoryProofs.NormalBath.Model.potential_stable
#print axioms MemoryProofs.NormalBath.Model.potential_bound
#print axioms MemoryProofs.NormalBath.Model.real_time
#print axioms MemoryProofs.BathTraceLimit.partition
#print axioms MemoryProofs.BathTraceLimit.weighted_limit
#print axioms MemoryProofs.BathTraceLimit.trace_limit
#print axioms MemoryProofs.BathTraceLimit.spin_entries
#print axioms MemoryProofs.BathTraceLimit.cofinal
#print axioms MemoryProofs.BathTraceLimit.diamond_net
#print axioms MemoryProofs.BathTraceLimit.inherit_bound
#print axioms MemoryProofs.BoundedStoreLimit.stages
#print axioms MemoryProofs.BoundedStoreLimit.identify
#print axioms MemoryProofs.BoundedStoreLimit.entries
#print axioms MemoryProofs.BoundedStoreLimit.diamond_limit
#print axioms MemoryProofs.BoundedStoreLimit.normal_from_rows

/- Trace the normal thermal channel back to the actual three-stage protocol. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root := `MemoryProofs.BoundedStoreLimit.normal_from_rows
  let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
  let required := [
    `MemoryProofs.CSSBoundedStore.channel_from_rows,
    `MemoryProofs.BoundedStoreLimit.stages,
    `MemoryProofs.BoundedStoreLimit.identify,
    `MemoryProofs.NormalBath.Model.finite_low,
    `MemoryProofs.BathRows.Stable.iterate,
    `MemoryProofs.BathDyson.orbit,
    `MemoryProofs.BathTraceLimit.weighted_limit,
    `MemoryProofs.DecodedSpinRepresentation.finite_representation,
    `MemoryProofs.OperationalLimit.closed_uniform_bound]
  for n in required do
    unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
  logInfo m!"Normal channel verified {required.length} proof dependencies, axioms {deps.axioms}."
#print axioms MemoryProofs.CSSCubeStars.star_unique
#print axioms MemoryProofs.CSSCubeStars.diamond
#print axioms MemoryProofs.CSSCubeStars.Domain.composite
#print axioms MemoryProofs.CSSCubeStars.Domain.two
#print axioms MemoryProofs.CSSCubeStars.Domain.chain
#print axioms MemoryProofs.CSSCubeStars.Domain.binary_rows
#print axioms MemoryProofs.CSSCongruenceStars.Charts.stabilizer_trivial
#print axioms MemoryProofs.CSSCongruenceStars.Charts.kernel_free
#print axioms MemoryProofs.CSSCongruenceStars.rank_step
#print axioms MemoryProofs.CSSCongruenceStars.Route.value
#print axioms MemoryProofs.CSSCongruenceStars.Charts.rows
#print axioms MemoryProofs.CSSCongruenceStars.projective_square

/- Audit the two levels of the congruence construction separately from dynamics. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root := `MemoryProofs.CSSCongruenceStars.Charts.rows
  let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
  let required := [
    `MemoryProofs.CSSCongruenceStars.Charts.stabilizer_trivial,
    `MemoryProofs.CSSCongruenceStars.Charts.kernel_free,
    `MemoryProofs.CSSCongruenceStars.rank_step,
    `MemoryProofs.CSSCongruenceStars.Route.value,
    `MemoryProofs.CSSCubeStars.star_unique,
    `MemoryProofs.CSSCubeStars.diamond,
    `MemoryProofs.CSSCubeStars.Domain.two,
    `MemoryProofs.CSSQuotientChecks.lift_from_stars,
    `MemoryProofs.CSSQuotientChecks.binary_orth]
  for n in required do
    unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
  logInfo m!"Congruence rows verified {required.length} proof dependencies, axioms {deps.axioms}."
#print axioms MemoryProofs.BoundedLadder.contraction
#print axioms MemoryProofs.BoundedLadder.normal
#print axioms MemoryProofs.BoundedLadder.escapes
#print axioms MemoryProofs.BoundedLadder.ladder_from_rows
#print axioms MemoryProofs.GJThree.prime_torsion
#print axioms MemoryProofs.GJThree.torsion_free
#print axioms MemoryProofs.GJThree.finite_factor
#print axioms MemoryProofs.GJThree.level_le
#print axioms MemoryProofs.GJThree.trivial_intersection
#print axioms MemoryProofs.GJThree.finite_image
#print axioms MemoryProofs.GJThree.deeper_kernel
#print axioms MemoryProofs.GJQuaternion.nrd_mul
#print axioms MemoryProofs.GJQuaternion.Split.product
#print axioms MemoryProofs.GJQuaternion.Split.determinant
#print axioms MemoryProofs.GJQuaternion.Split.faithful
#print axioms MemoryProofs.GJQuaternion.Arithmetic.recover
#print axioms MemoryProofs.GJQuaternion.Arithmetic.injective
#print axioms MemoryProofs.GJQuaternion.Arithmetic.equation
#print axioms MemoryProofs.GJQuaternion.Arithmetic.tower
#print axioms MemoryProofs.GJQuaternion.Arithmetic.no_torsion
#print axioms MemoryProofs.GJTree.fixes
#print axioms MemoryProofs.GJTree.Place.exchange
#print axioms MemoryProofs.GJTree.Place.stabilizer
#print axioms MemoryProofs.GJTree.special
#print axioms MemoryProofs.GJTree.preserves_parity
#print axioms MemoryProofs.GJTree.stabilizer_test
#print axioms MemoryProofs.GJOrbits.finite_reps
#print axioms MemoryProofs.GJOrbits.finite_stabilizer
#print axioms MemoryProofs.GJOrbits.kernel_reps
#print axioms MemoryProofs.GJOrbits.orbit_table
#print axioms MemoryProofs.GJOrbits.free
#print axioms MemoryProofs.GJOrbits.vertices
#print axioms MemoryProofs.GJStalk.Reduction.product
#print axioms MemoryProofs.GJStalk.Reduction.special
#print axioms MemoryProofs.GJStalk.residues
#print axioms MemoryProofs.GJStalk.sigma_mul
#print axioms MemoryProofs.GJStalk.common
#print axioms MemoryProofs.GJStalk.cocycle
#print axioms MemoryProofs.GJStalk.naturality
#print axioms MemoryProofs.GJDescent.det_change
#print axioms MemoryProofs.GJDescent.rebase
#print axioms MemoryProofs.GJDescent.recover_corner
#print axioms MemoryProofs.GJDescent.descended
#print axioms MemoryProofs.GJDual.inverse
#print axioms MemoryProofs.GJDual.annihilator
#print axioms MemoryProofs.GJDeck.same
#print axioms MemoryProofs.GJDeck.table
#print axioms MemoryProofs.GJDeck.right_translation
#print axioms MemoryProofs.GJDeck.vertex_levels
#print axioms MemoryProofs.GJResidue.uniformizer
#print axioms MemoryProofs.GJResidue.coordinate
#print axioms MemoryProofs.GJResidue.all_lines
#print axioms MemoryProofs.GJResidue.full_star
#print axioms MemoryProofs.GJResidue.selected_encoder

/- Verify that the arithmetic and descent results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJDescent.descended, [`MemoryProofs.GJDescent.rebase,
      `MemoryProofs.GJStalk.naturality,
      `MemoryProofs.GJStalk.residues,
      `MemoryProofs.CSSProjectiveStalk.endpoint_character,
      `MemoryProofs.GJOrbits.vertices,
      `MemoryProofs.GJOrbits.finite_stabilizer,
      `MemoryProofs.GJOrbits.kernel_reps,
      `MemoryProofs.GJTree.stabilizer_test,
      `MemoryProofs.GJQuaternion.Arithmetic.no_torsion,
      `MemoryProofs.GJThree.prime_torsion,
      `MemoryProofs.GJQuaternion.Split.faithful,
      `MemoryProofs.GJQuaternion.Split.determinant]),
    (`MemoryProofs.GJDeck.vertex_levels, [`MemoryProofs.GJDeck.table,
      `MemoryProofs.GJThree.deeper_kernel,
      `MemoryProofs.GJThree.finite_image,
      `MemoryProofs.GJOrbits.vertices]),
    (`MemoryProofs.GJResidue.selected_encoder, [`MemoryProofs.GJResidue.full_star,
      `MemoryProofs.GJResidue.all_lines,
      `MemoryProofs.CSSStalkAction.equivariant,
      `MemoryProofs.CSSProjectiveStalk.injective]),
    (`MemoryProofs.GJDual.annihilator, [`MemoryProofs.GJDescent.rebase,
      `MemoryProofs.GJStalk.cocycle,
      `MemoryProofs.GJDual.inverse])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."
#print axioms MemoryProofs.GJOrder.spans
#print axioms MemoryProofs.GJOrder.clear_real
#print axioms MemoryProofs.GJOrder.bound
#print axioms MemoryProofs.GJOrder.finite_standard
#print axioms MemoryProofs.GJOrder.maximal_order
#print axioms MemoryProofs.GJAdele.window_open
#print axioms MemoryProofs.GJAdele.isolated
#print axioms MemoryProofs.GJAdele.discrete
#print axioms MemoryProofs.GJAdele.closed
#print axioms MemoryProofs.GJAdele.embed_inj
#print axioms MemoryProofs.GJAdele.closed_embedding
#print axioms MemoryProofs.GJAdele.arithmetic_closed
#print axioms MemoryProofs.GJPolynomial.prime_poly
#print axioms MemoryProofs.GJPolynomial.shape
#print axioms MemoryProofs.GJPolynomial.reduction
#print axioms MemoryProofs.GJPolynomial.prescribe
#print axioms MemoryProofs.GJReal.rescale
#print axioms MemoryProofs.GJReal.opposite
#print axioms MemoryProofs.GJReal.roots
#print axioms MemoryProofs.GJReal.real_field
#print axioms MemoryProofs.GJReal.lift_field
#print axioms MemoryProofs.GJField.factors
#print axioms MemoryProofs.GJField.profile
#print axioms MemoryProofs.GJField.construct
#print axioms MemoryProofs.GJHamilton.hensel
#print axioms MemoryProofs.GJHamilton.at_three
#print axioms MemoryProofs.GJHamilton.at_two
#print axioms MemoryProofs.GJHamilton.agrees
#print axioms MemoryProofs.GJHamilton.onto
#print axioms MemoryProofs.GJHamilton.integral_three
#print axioms MemoryProofs.GJHamilton.place_two
#print axioms MemoryProofs.GJConductor.coprime
#print axioms MemoryProofs.GJConductor.fibre
#print axioms MemoryProofs.GJConductor.generated
#print axioms MemoryProofs.GJConductor.size
#print axioms MemoryProofs.GJConductor.arithmetic_field
#print axioms MemoryProofs.GJReduction.anisotropic
#print axioms MemoryProofs.GJReduction.pack_scalar
#print axioms MemoryProofs.GJReduction.scalar_norm
#print axioms MemoryProofs.GJReduction.continuous_left
#print axioms MemoryProofs.GJReduction.continuous_norm
#print axioms MemoryProofs.GJReduction.continuous_norms
#print axioms MemoryProofs.GJReduction.lift_diag
#print axioms MemoryProofs.GJCocompact.finite_norms
#print axioms MemoryProofs.GJCocompact.compact_representatives
#print axioms MemoryProofs.GJCocompact.collision
#print axioms MemoryProofs.GJCocompact.adelic
#print axioms MemoryProofs.GJAdelicOrbits.compact_arch
#print axioms MemoryProofs.GJAdelicOrbits.arch_bound
#print axioms MemoryProofs.GJAdelicOrbits.finite_labels
#print axioms MemoryProofs.GJAdelicOrbits.table
#print axioms MemoryProofs.GJBase.places
#print axioms MemoryProofs.GJBase.build
#print axioms MemoryProofs.GJBase.even_four
#print axioms MemoryProofs.GJCompletion.principal
#print axioms MemoryProofs.GJCompletion.congr
#print axioms MemoryProofs.GJCompletion.adic
#print axioms MemoryProofs.GJLocal.contract
#print axioms MemoryProofs.GJLocal.complete
#print axioms MemoryProofs.GJLocal.unramified
#print axioms MemoryProofs.GJLocal.denominator
#print axioms MemoryProofs.GJLocal.onto
#print axioms MemoryProofs.GJLocal.size
#print axioms MemoryProofs.GJLocal.pid
#print axioms MemoryProofs.GJActual.contained
#print axioms MemoryProofs.GJActual.three_char
#print axioms MemoryProofs.GJActual.three_prime
#print axioms MemoryProofs.GJActual.three_finite
#print axioms MemoryProofs.GJActual.two_char
#print axioms MemoryProofs.GJActual.two_places
#print axioms MemoryProofs.GJActual.group_exists
#print axioms MemoryProofs.GJActual.tower
#print axioms MemoryProofs.GJActual.free
#print axioms MemoryProofs.GJActual.closed
#print axioms MemoryProofs.GJActual.finite_deck
#print axioms MemoryProofs.GJActual.local_data
#print axioms MemoryProofs.GJActual.order_away
#print axioms MemoryProofs.GJFamily.table
#print axioms MemoryProofs.GJIntegral.clear
#print axioms MemoryProofs.GJIntegral.odd_entry
#print axioms MemoryProofs.GJIntegral.odd_order
#print axioms MemoryProofs.GJIntegral.block_map
#print axioms MemoryProofs.GJIntegral.full_matrix
#print axioms MemoryProofs.GJRamification.two_dvd
#print axioms MemoryProofs.GJRamification.uniform_two
#print axioms MemoryProofs.GJRamification.outside_two
#print axioms MemoryProofs.GJRamification.odd_relation
#print axioms MemoryProofs.GJRamification.odd_split
#print axioms MemoryProofs.GJRamification.nonsquare
#print axioms MemoryProofs.GJRamification.field_obstruction
#print axioms MemoryProofs.GJRamification.anisotropic
#print axioms MemoryProofs.GJRamification.extra_definite
#print axioms MemoryProofs.GJRamification.real_definite
#print axioms MemoryProofs.GJRamification.extend_matrix
#print axioms MemoryProofs.GJRamification.split_elsewhere
#print axioms MemoryProofs.GJRamification.four_places

/- Verify that the number field and compactness results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJBase.even_four, [`MemoryProofs.GJBase.build,
      `MemoryProofs.GJConductor.arithmetic_field,
      `MemoryProofs.GJConductor.coprime,
      `MemoryProofs.GJField.construct,
      `MemoryProofs.GJReal.roots,
      `MemoryProofs.GJReal.real_field,
      `MemoryProofs.GJPolynomial.prescribe,
      `MemoryProofs.GJOrder.maximal_order,
      `MemoryProofs.GJOrder.bound,
      `MemoryProofs.GJReduction.anisotropic]),
    (`MemoryProofs.GJFamily.table, [`MemoryProofs.GJAdelicOrbits.table,
      `MemoryProofs.GJDeck.vertex_levels,
      `MemoryProofs.GJAdele.arithmetic_closed,
      `MemoryProofs.GJAdele.isolated,
      `MemoryProofs.GJAdelicOrbits.arch_bound,
      `MemoryProofs.GJCocompact.adelic,
      `MemoryProofs.GJCocompact.collision,
      `MemoryProofs.GJCocompact.finite_norms,
      `MemoryProofs.GJThree.torsion_free,
      `MemoryProofs.GJActual.group_exists,
      `MemoryProofs.GJActual.two_places,
      `MemoryProofs.GJActual.three_prime,
      `MemoryProofs.GJLocal.pid,
      `MemoryProofs.GJLocal.size,
      `MemoryProofs.GJLocal.denominator,
      `MemoryProofs.GJCompletion.adic]),
    (`MemoryProofs.GJActual.local_data, [`MemoryProofs.GJHamilton.place_two,
      `MemoryProofs.GJHamilton.at_two,
      `MemoryProofs.GJHamilton.hensel,
      `MemoryProofs.GJLocal.onto]),
    (`MemoryProofs.GJActual.free, [`MemoryProofs.GJHamilton.integral_three,
      `MemoryProofs.GJHamilton.at_three,
      `MemoryProofs.GJHamilton.onto,
      `MemoryProofs.GJLocal.unramified,
      `MemoryProofs.GJQuaternion.Arithmetic.no_torsion]),
    (`MemoryProofs.GJRamification.four_places, [`MemoryProofs.GJBase.even_four,
      `MemoryProofs.GJRamification.real_definite,
      `MemoryProofs.GJRamification.extra_definite,
      `MemoryProofs.GJRamification.uniform_two,
      `MemoryProofs.GJRamification.nonsquare,
      `MemoryProofs.GJRamification.field_obstruction,
      `MemoryProofs.GJRamification.split_elsewhere,
      `MemoryProofs.GJRamification.odd_relation,
      `MemoryProofs.GJRamification.extend_matrix,
      `MemoryProofs.GJIntegral.full_matrix,
      `MemoryProofs.GJIntegral.odd_order,
      `MemoryProofs.GJOrder.clear_real,
      `MemoryProofs.GJActual.tower,
      `MemoryProofs.GJActual.finite_deck,
      `MemoryProofs.GJActual.free])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."
#print axioms MemoryProofs.GJFiniteBox.compact_local
#print axioms MemoryProofs.GJFiniteBox.compact_box
#print axioms MemoryProofs.GJFiniteBox.open_box
#print axioms MemoryProofs.GJFiniteBox.exponent
#print axioms MemoryProofs.GJFiniteBox.one_pole
#print axioms MemoryProofs.GJFiniteBox.reduce
#print axioms MemoryProofs.GJDomain.pick
#print axioms MemoryProofs.GJDomain.unique
#print axioms MemoryProofs.GJDomain.continuous_mixed
#print axioms MemoryProofs.GJDomain.continuous_inverse
#print axioms MemoryProofs.GJDomain.select
#print axioms MemoryProofs.GJDomain.bounded
#print axioms MemoryProofs.GJDomain.fundamental
#print axioms MemoryProofs.GJHaar.reflect
#print axioms MemoryProofs.GJHaar.enlarge
#print axioms MemoryProofs.GJHaar.unbounded
#print axioms MemoryProofs.GJHaar.countable
#print axioms MemoryProofs.GJHaar.locally
#print axioms MemoryProofs.GJHaar.cover
#print axioms MemoryProofs.GJAxis.turn
#print axioms MemoryProofs.GJAxis.pivot
#print axioms MemoryProofs.GJAxis.pair
#print axioms MemoryProofs.GJAxis.local_axis
#print axioms MemoryProofs.GJAxis.top_two
#print axioms MemoryProofs.GJAxis.unit_at
#print axioms MemoryProofs.GJAxis.almost
#print axioms MemoryProofs.GJAxis.axis
#print axioms MemoryProofs.GJVolume.pure_sq
#print axioms MemoryProofs.GJVolume.involution
#print axioms MemoryProofs.GJVolume.axis_pair
#print axioms MemoryProofs.GJVolume.continuous_act
#print axioms MemoryProofs.GJVolume.add_act
#print axioms MemoryProofs.GJVolume.inv_act
#print axioms MemoryProofs.GJVolume.preserve
#print axioms MemoryProofs.GJVolume.compact
#print axioms MemoryProofs.GJQuotient.table
#print axioms MemoryProofs.GJPatch.inside
#print axioms MemoryProofs.GJPatch.bounded
#print axioms MemoryProofs.GJPatch.recover
#print axioms MemoryProofs.GJPatch.maximal
#print axioms MemoryProofs.GJFrame.extreme
#print axioms MemoryProofs.GJFrame.basis
#print axioms MemoryProofs.GJFrame.stable
#print axioms MemoryProofs.GJConjugate.entries
#print axioms MemoryProofs.GJConjugate.scale
#print axioms MemoryProofs.GJConjugate.denominator
#print axioms MemoryProofs.GJConjugate.center
#print axioms MemoryProofs.GJConjugate.extract
#print axioms MemoryProofs.GJConjugate.integral
#print axioms MemoryProofs.GJConjugate.selected
#print axioms MemoryProofs.GJTransport.proj_star
#print axioms MemoryProofs.GJTransport.proj_scalar
#print axioms MemoryProofs.GJTransport.three_other
#print axioms MemoryProofs.GJTransport.three_eq
#print axioms MemoryProofs.GJTransport.member
#print axioms MemoryProofs.GJTransport.frame_split
#print axioms MemoryProofs.GJTransport.preframe
#print axioms MemoryProofs.GJNeighborhood.near_one
#print axioms MemoryProofs.GJNeighborhood.near_std
#print axioms MemoryProofs.GJNeighborhood.cont_component
#print axioms MemoryProofs.GJNeighborhood.cont_matrix
#print axioms MemoryProofs.GJNeighborhood.near_open
#print axioms MemoryProofs.GJNeighborhood.cont_diff
#print axioms MemoryProofs.GJNeighborhood.small
#print axioms MemoryProofs.GJDouble.away_integral
#print axioms MemoryProofs.GJDouble.move_entry
#print axioms MemoryProofs.GJDouble.same
#print axioms MemoryProofs.GJDouble.compare
#print axioms MemoryProofs.GJDouble.orbits
#print axioms MemoryProofs.GJFixed.trace_integral
#print axioms MemoryProofs.GJFixed.at_three
#print axioms MemoryProofs.GJFixed.integral_test
#print axioms MemoryProofs.GJFixed.fixed
#print axioms MemoryProofs.GJFixed.finite_stabilizer
#print axioms MemoryProofs.GJTransport.lift_frame
#print axioms MemoryProofs.GJDouble.chambers
#print axioms MemoryProofs.GJFaces.pin_comp
#print axioms MemoryProofs.GJFaces.reps
#print axioms MemoryProofs.GJFaces.restriction
#print axioms MemoryProofs.GJFaces.compose
#print axioms MemoryProofs.GJFaces.incidence
#print axioms MemoryProofs.GJRows.field_card
#print axioms MemoryProofs.GJRows.kill
#print axioms MemoryProofs.GJRows.descended
#print axioms MemoryProofs.GJWitness.quotient_of_cover
#print axioms MemoryProofs.GJWitness.four_places

/- Verify that the adelic quotient and incidence results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJWitness.four_places, [`MemoryProofs.GJRamification.four_places,
      `MemoryProofs.GJWitness.quotient_of_cover,
      `MemoryProofs.GJVolume.compact,
      `MemoryProofs.GJConjugate.selected,
      `MemoryProofs.GJDouble.orbits,
      `MemoryProofs.GJFixed.finite_stabilizer,
      `MemoryProofs.GJFaces.incidence]),
    (`MemoryProofs.GJVolume.compact, [`MemoryProofs.GJVolume.preserve,
      `MemoryProofs.GJVolume.axis_pair,
      `MemoryProofs.GJVolume.inv_act,
      `MemoryProofs.GJAxis.axis,
      `MemoryProofs.GJAxis.local_axis,
      `MemoryProofs.GJAxis.pivot,
      `MemoryProofs.GJHaar.reflect,
      `MemoryProofs.GJHaar.locally,
      `MemoryProofs.GJHaar.cover,
      `MemoryProofs.GJHaar.countable,
      `MemoryProofs.GJHaar.unbounded,
      `MemoryProofs.GJHaar.enlarge,
      `MemoryProofs.GJDomain.fundamental,
      `MemoryProofs.GJDomain.unique,
      `MemoryProofs.GJDomain.pick,
      `MemoryProofs.GJDomain.bounded,
      `MemoryProofs.GJFiniteBox.one_pole,
      `MemoryProofs.GJFiniteBox.exponent,
      `MemoryProofs.GJFiniteBox.compact_local,
      `MemoryProofs.GJCocompact.adelic,
      `MemoryProofs.GJAdele.discrete]),
    (`MemoryProofs.GJConjugate.selected, [`MemoryProofs.GJConjugate.integral,
      `MemoryProofs.GJConjugate.extract,
      `MemoryProofs.GJConjugate.denominator,
      `MemoryProofs.GJFrame.stable,
      `MemoryProofs.GJFrame.basis,
      `MemoryProofs.GJPatch.maximal,
      `MemoryProofs.GJPatch.recover,
      `MemoryProofs.GJFiniteBox.one_pole,
      `MemoryProofs.GJActual.local_data]),
    (`MemoryProofs.GJFaces.incidence, [`MemoryProofs.GJFaces.reps,
      `MemoryProofs.GJFaces.restriction,
      `MemoryProofs.GJDouble.chambers,
      `MemoryProofs.GJDouble.compare,
      `MemoryProofs.GJNeighborhood.small,
      `MemoryProofs.GJNeighborhood.near_open,
      `MemoryProofs.GJTransport.lift_frame,
      `MemoryProofs.GJTransport.member,
      `MemoryProofs.GJVolume.compact,
      `MemoryProofs.GJFixed.fixed,
      `MemoryProofs.GJFixed.integral_test,
      `MemoryProofs.GJFixed.at_three,
      `MemoryProofs.GJDeck.table]),
    (`MemoryProofs.GJRows.descended, [`MemoryProofs.GJRows.kill,
      `MemoryProofs.GJRows.field_card,
      `MemoryProofs.GJDescent.descended,
      `MemoryProofs.GJDouble.orbits,
      `MemoryProofs.GJFixed.finite_stabilizer,
      `MemoryProofs.GJFixed.trace_integral,
      `MemoryProofs.GJStalk.naturality])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.GJStar.exchange_reverse
#print axioms MemoryProofs.GJStar.swap_integral
#print axioms MemoryProofs.GJStar.oppose
#print axioms MemoryProofs.GJStar.fixes_side
#print axioms MemoryProofs.GJStar.side_det
#print axioms MemoryProofs.GJStar.other
#print axioms MemoryProofs.GJStar.endpoint_iff
#print axioms MemoryProofs.GJStar.relative_det
#print axioms MemoryProofs.GJStar.relative_comp
#print axioms MemoryProofs.GJStar.relative_inv
#print axioms MemoryProofs.GJStar.relative_integral
#print axioms MemoryProofs.GJStar.label_none
#print axioms MemoryProofs.GJStar.label_equiv
#print axioms MemoryProofs.GJStar.lift_line
#print axioms MemoryProofs.GJStar.frames
#print axioms MemoryProofs.GJStar.chart
#print axioms MemoryProofs.GJStar.swap_lattice
#print axioms MemoryProofs.GJStar.in_standard_neighbor
#print axioms MemoryProofs.GJStar.reduced_move
#print axioms MemoryProofs.GJStar.residue_preimage
#print axioms MemoryProofs.GJStar.dilate_move
#print axioms MemoryProofs.GJStar.dilate_swap
#print axioms MemoryProofs.GJStar.normalize_endpoint
#print axioms MemoryProofs.GJStar.normalized_lattice
#print axioms MemoryProofs.GJStar.all_lattices
#print axioms MemoryProofs.GJStar.restriction_row
#print axioms MemoryProofs.GJStar.actual_kernel
#print axioms MemoryProofs.GJStar.actual_surjective
#print axioms MemoryProofs.GJStar.actual_chart
#print axioms MemoryProofs.GJStar.actual_lattices
#print axioms MemoryProofs.GJChambers.translate
#print axioms MemoryProofs.GJChambers.local_product
#print axioms MemoryProofs.GJChambers.quotient_star
#print axioms MemoryProofs.GJChambers.quotient_coordinates
#print axioms MemoryProofs.GJChambers.count
#print axioms MemoryProofs.GJChambers.four_places_stars
#print axioms MemoryProofs.GJChambers.rows_on_star

/- Verify that the local stars and congruence quotients results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJChambers.four_places_stars, [`MemoryProofs.GJWitness.four_places,
      `MemoryProofs.GJChambers.count,
      `MemoryProofs.GJChambers.quotient_coordinates,
      `MemoryProofs.GJChambers.quotient_star,
      `MemoryProofs.GJChambers.local_product,
      `MemoryProofs.GJStar.actual_chart,
      `MemoryProofs.GJStar.actual_kernel,
      `MemoryProofs.GJFixed.fixed]),
    (`MemoryProofs.GJStar.actual_lattices, [`MemoryProofs.GJStar.actual_surjective,
      `MemoryProofs.GJStar.actual_kernel,
      `MemoryProofs.GJStar.all_lattices,
      `MemoryProofs.GJStar.normalized_lattice,
      `MemoryProofs.GJStar.normalize_endpoint,
      `MemoryProofs.GJStar.dilate_swap,
      `MemoryProofs.GJStar.residue_preimage,
      `MemoryProofs.GJStar.in_standard_neighbor,
      `MemoryProofs.GJStar.swap_lattice,
      `MemoryProofs.GJStar.lift_line]),
    (`MemoryProofs.GJChambers.rows_on_star, [`MemoryProofs.GJChambers.quotient_coordinates,
      `MemoryProofs.GJStar.chart,
      `MemoryProofs.GJStar.label_equiv,
      `MemoryProofs.GJStar.other,
      `MemoryProofs.GJStar.swap_integral,
      `MemoryProofs.GJStar.restriction_row,
      `MemoryProofs.CSSStalkAction.incident_action])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.GJCoefficients.polynomial_dvd
#print axioms MemoryProofs.GJCoefficients.residue_card
#print axioms MemoryProofs.GJCoefficients.positive_degree
#print axioms MemoryProofs.GJCoefficients.common_pos
#print axioms MemoryProofs.GJCoefficients.coefficient_card
#print axioms MemoryProofs.GJTensor.tensor_transpose
#print axioms MemoryProofs.GJTensor.tensor_mul
#print axioms MemoryProofs.GJTensor.tensor_one
#print axioms MemoryProofs.GJTensor.injective_of_left_inverse
#print axioms MemoryProofs.GJTensor.tensor_injective
#print axioms MemoryProofs.GJTensor.weighted_pullback
#print axioms MemoryProofs.GJTensor.transpose_nullity
#print axioms MemoryProofs.GJTensor.tensor_col_fiber
#print axioms MemoryProofs.GJTensor.tensor_fiber
#print axioms MemoryProofs.GJTensor.oneAxis_square
#print axioms MemoryProofs.GJTensor.oneAxis_commutes
#print axioms MemoryProofs.GJTensor.axis_apply
#print axioms MemoryProofs.GJTensor.tensor_fixes
#print axioms MemoryProofs.GJTensor.fiber_eq_range
#print axioms MemoryProofs.GJVertexStalk.factor_injective
#print axioms MemoryProofs.GJVertexStalk.liftChamber_projection
#print axioms MemoryProofs.GJVertexStalk.chamberFrame_spec
#print axioms MemoryProofs.GJVertexStalk.star_factorization
#print axioms MemoryProofs.GJVertexStalk.star_injective
#print axioms MemoryProofs.GJVertexStalk.coordinate_sizes
#print axioms MemoryProofs.GJVertexStalk.star_retraction
#print axioms MemoryProofs.GJVertexStalk.factor_nullity
#print axioms MemoryProofs.GJVertexStalk.rebase_tensor
#print axioms MemoryProofs.GJVertexStalk.dual_product
#print axioms MemoryProofs.GJVerticalFlags.factor_d
#print axioms MemoryProofs.GJVerticalFlags.factor_grade
#print axioms MemoryProofs.GJVerticalFlags.differential
#print axioms MemoryProofs.GJVerticalFlags.flag_grade_bound
#print axioms MemoryProofs.GJVerticalFlags.grade_bound
#print axioms MemoryProofs.GJVerticalFlags.graded
#print axioms MemoryProofs.GJVerticalFlags.retained_card
#print axioms MemoryProofs.GJVerticalFlags.factor_square
#print axioms MemoryProofs.GJVerticalFlags.axis_square
#print axioms MemoryProofs.GJVerticalFlags.axis_commutes
#print axioms MemoryProofs.GJVerticalFlags.four_places_local

/- Verify that the finite coefficients and four-direction stalks results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJCoefficients.residueEmbedding, [`MemoryProofs.GJCoefficients.embed,
      `MemoryProofs.GJCoefficients.residue_card,
      `MemoryProofs.GJCoefficients.common_pos,
      `MemoryProofs.GJCoefficients.polynomial_dvd,
      `MemoryProofs.GJRows.field_card]),
    (`MemoryProofs.GJVertexStalk.star_retraction, [`MemoryProofs.GJVertexStalk.star_injective,
      `MemoryProofs.GJVertexStalk.star_factorization,
      `MemoryProofs.GJVertexStalk.factor_injective,
      `MemoryProofs.GJChambers.quotient_coordinates,
      `MemoryProofs.GJStar.restriction_row,
      `MemoryProofs.GJTensor.tensor_injective,
      `MemoryProofs.GJTensor.weighted_pullback,
      `MemoryProofs.GJTensor.transpose_nullity,
      `MemoryProofs.CSSFlagGeometry.vertical_grading]),
    (`MemoryProofs.GJVertexStalk.dual_product, [`MemoryProofs.GJVertexStalk.star_factorization,
      `MemoryProofs.GJVertexStalk.factor_nullity,
      `MemoryProofs.GJTensor.fiber_eq_range,
      `MemoryProofs.GJTensor.axis_apply,
      `MemoryProofs.GJTensor.tensor_fixes,
      `MemoryProofs.GJTensor.tensor_fiber,
      `MemoryProofs.CSSAnchorSplit.kernel_coordinates]),
    (`MemoryProofs.GJVertexStalk.rebase_tensor, [`MemoryProofs.GJDescent.rebase,
      `MemoryProofs.GJStalk.naturality,
      `MemoryProofs.GJTensor.tensor_mul,
      `MemoryProofs.GJRows.kill]),
    (`MemoryProofs.GJVerticalFlags.four_places_local, [`MemoryProofs.GJChambers.four_places_stars,
      `MemoryProofs.GJVertexStalk.star_injective,
      `MemoryProofs.GJVerticalFlags.graded,
      `MemoryProofs.GJVerticalFlags.retained_card,
      `MemoryProofs.GJVerticalFlags.factor_grade,
      `MemoryProofs.CSSFlagGeometry.tensor_grading]),
    (`MemoryProofs.GJVerticalFlags.axis_commutes, [`MemoryProofs.GJTensor.oneAxis_commutes,
      `MemoryProofs.GJTensor.tensor_mul])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.GJFaceGeometry.liftShape_make
#print axioms MemoryProofs.GJFaceGeometry.liftShape_translate
#print axioms MemoryProofs.GJFaceGeometry.shape_mk
#print axioms MemoryProofs.GJFaceGeometry.restrict_make
#print axioms MemoryProofs.GJFaceGeometry.shape_lower
#print axioms MemoryProofs.GJFaceGeometry.lower_same
#print axioms MemoryProofs.GJFaceGeometry.combine_one
#print axioms MemoryProofs.GJFaceGeometry.one_commutes
#print axioms MemoryProofs.GJFaceGeometry.below_refl
#print axioms MemoryProofs.GJFaceGeometry.below_trans
#print axioms MemoryProofs.GJFaceGeometry.step_below
#print axioms MemoryProofs.GJFaceGeometry.rank_one
#print axioms MemoryProofs.GJFaceGeometry.rank_step
#print axioms MemoryProofs.GJFaceGeometry.rank_bound
#print axioms MemoryProofs.GJFaceGeometry.shape_one
#print axioms MemoryProofs.GJFaceGeometry.shape_two
#print axioms MemoryProofs.GJFaceGeometry.diamond
#print axioms MemoryProofs.GJFaceGeometry.restrict_translate
#print axioms MemoryProofs.GJFaceGeometry.restrict_comp
#print axioms MemoryProofs.GJFaceGeometry.exists_shift
#print axioms MemoryProofs.GJFaceGeometry.shift_spec
#print axioms MemoryProofs.GJFaceGeometry.shift_unique
#print axioms MemoryProofs.GJFaceGeometry.shift_comp
#print axioms MemoryProofs.GJFaceGeometry.square_shift
#print axioms MemoryProofs.GJFaceFlags.extend_apply
#print axioms MemoryProofs.GJFaceFlags.subface_bijective
#print axioms MemoryProofs.GJFaceFlags.subface_count
#print axioms MemoryProofs.GJFaceFlags.subface_step
#print axioms MemoryProofs.GJHorizontal.boundary_square
#print axioms MemoryProofs.GJHorizontal.horizontal_entry
#print axioms MemoryProofs.GJHorizontal.horizontal_preserves_upper
#print axioms MemoryProofs.GJHorizontal.vertical_support
#print axioms MemoryProofs.GJHorizontal.flag_equations
#print axioms MemoryProofs.GJCubical.permute_graded
#print axioms MemoryProofs.GJCubical.interval_d
#print axioms MemoryProofs.GJCubical.interval_grade
#print axioms MemoryProofs.GJCubical.arrow_ne
#print axioms MemoryProofs.GJCubical.contract_graded
#print axioms MemoryProofs.GJCubical.head_tail
#print axioms MemoryProofs.GJCubical.arrow_succ
#print axioms MemoryProofs.GJCubical.contract_d
#print axioms MemoryProofs.GJCubical.arrow_congr
#print axioms MemoryProofs.GJCubical.arbitrary_d
#print axioms MemoryProofs.GJCubical.arbitrary_grade
#print axioms MemoryProofs.GJHorizontalFiber.entries
#print axioms MemoryProofs.GJHorizontalFiber.graded
#print axioms MemoryProofs.GJHorizontalFiber.faceIndex_card
#print axioms MemoryProofs.GJHorizontalFiber.retained_at_face

/- Verify that the quotient flags and horizontal contractions results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJFaceGeometry.diamond, [`MemoryProofs.GJFaceGeometry.shape_one,
      `MemoryProofs.GJFaceGeometry.shape_two,
      `MemoryProofs.GJFaceGeometry.one_commutes,
      `MemoryProofs.GJFaces.compose]),
    (`MemoryProofs.GJFaceGeometry.square_shift, [`MemoryProofs.GJFaceGeometry.shift_comp,
      `MemoryProofs.GJFaceGeometry.shift_unique,
      `MemoryProofs.GJFaces.reps,
      `MemoryProofs.GJFaceGeometry.restrict_comp]),
    (`MemoryProofs.GJFaceFlags.subface_step, [`MemoryProofs.GJFaceFlags.subface_bijective,
      `MemoryProofs.GJFaceGeometry.lower_same,
      `MemoryProofs.GJFaceGeometry.shape_lower,
      `MemoryProofs.GJFaces.compose]),
    (`MemoryProofs.GJHorizontal.boundary_square, [`MemoryProofs.GJFaceGeometry.diamond,
      `MemoryProofs.GJHorizontal.boundary]),
    (`MemoryProofs.GJHorizontal.flag_equations, [`MemoryProofs.GJHorizontal.boundary_square,
      `MemoryProofs.CSSFlagGeometry.flag_differentials,
      `MemoryProofs.GJFaceGeometry.below_trans]),
    (`MemoryProofs.GJHorizontalFiber.entries, [`MemoryProofs.GJFaceFlags.subface_step,
      `MemoryProofs.GJCubical.arbitrary_d,
      `MemoryProofs.GJCubical.contract_d,
      `MemoryProofs.CSSFlagContraction.tensor]),
    (`MemoryProofs.GJHorizontalFiber.graded, [`MemoryProofs.GJCubical.arbitrary_grade,
      `MemoryProofs.GJCubical.contract_graded,
      `MemoryProofs.CSSFlagGeometry.tensor_grading])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.GJFlagRetraction.rank_chart
#print axioms MemoryProofs.GJFlagRetraction.differential
#print axioms MemoryProofs.GJFlagRetraction.retained_count
#print axioms MemoryProofs.GJFlagRetraction.hom_support
#print axioms MemoryProofs.GJFlagRetraction.retraction_support
#print axioms MemoryProofs.GJFlagRetraction.graded
#print axioms MemoryProofs.GJFlagRetraction.vertical_chart_support
#print axioms MemoryProofs.GJFlagRetraction.induced
#print axioms MemoryProofs.GJFlagRetraction.retained_gj

/- Verify that the global horizontal retraction results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJFlagRetraction.differential, [`MemoryProofs.GJFlagRetraction.flags,
      `MemoryProofs.GJHorizontalFiber.entries,
      `MemoryProofs.GJFaceFlags.subfaceChart,
      `MemoryProofs.CSSFlagContraction.assemble]),
    (`MemoryProofs.GJFlagRetraction.induced, [`MemoryProofs.GJFlagRetraction.differential,
      `MemoryProofs.GJFlagRetraction.hom_support,
      `MemoryProofs.GJFlagRetraction.retraction_support,
      `MemoryProofs.GJFlagRetraction.rank_chart,
      `MemoryProofs.GJFlagRetraction.vertical_chart_support,
      `MemoryProofs.GJHorizontal.flag_equations,
      `MemoryProofs.CSSFlagGeometry.induced]),
    (`MemoryProofs.GJFlagRetraction.retained_gj, [`MemoryProofs.GJFlagRetraction.retained_count,
      `MemoryProofs.GJHorizontalFiber.faceIndex_card,
      `MemoryProofs.GJHorizontal.tableFintype])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.GJStalkBlocks.weight_mul
#print axioms MemoryProofs.GJStalkBlocks.block_comp
#print axioms MemoryProofs.GJStalkBlocks.block_is_row
#print axioms MemoryProofs.GJVerticalMatrix.frame_face
#print axioms MemoryProofs.GJVerticalMatrix.fits
#print axioms MemoryProofs.GJVerticalMatrix.blockAt_comp
#print axioms MemoryProofs.GJVerticalMatrix.diagram_same
#print axioms MemoryProofs.GJVerticalMatrix.shift_same
#print axioms MemoryProofs.GJVerticalMatrix.quotientBlock_mask
#print axioms MemoryProofs.GJVerticalMatrix.quotientBlock_comp
#print axioms MemoryProofs.GJVerticalMatrix.coboundary_support
#print axioms MemoryProofs.GJVerticalMatrix.coboundary_square
#print axioms MemoryProofs.GJVerticalMatrix.boundary_square
#print axioms MemoryProofs.GJVerticalMatrix.boundary_support
#print axioms MemoryProofs.GJVerticalMatrix.local_card
#print axioms MemoryProofs.GJVerticalMatrix.has_face
#print axioms MemoryProofs.GJVerticalMatrix.total_square
#print axioms MemoryProofs.GJVerticalMatrix.retained_count_actual
#print axioms MemoryProofs.GJVerticalMatrix.actual_induced

/- Verify that the actual stalk differential on quotient flags results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJStalkBlocks.block_comp, [`MemoryProofs.GJStalkBlocks.weight_mul,
      `MemoryProofs.GJStalk.common,
      `MemoryProofs.GJStalk.sigma_mul,
      `MemoryProofs.GJStalk.residues]),
    (`MemoryProofs.GJVerticalMatrix.quotientBlock_comp, [`MemoryProofs.GJVerticalMatrix.blockAt_comp,
      `MemoryProofs.GJVerticalMatrix.fits,
      `MemoryProofs.GJVerticalMatrix.shift_same,
      `MemoryProofs.GJFaceGeometry.shift_comp,
      `MemoryProofs.GJFaceGeometry.shift_unique,
      `MemoryProofs.GJFaceGeometry.shift_spec,
      `MemoryProofs.GJStalkBlocks.block_comp,
      `MemoryProofs.GJTensor.tensor_mul]),
    (`MemoryProofs.GJVerticalMatrix.boundary_square, [`MemoryProofs.GJVerticalMatrix.coboundary_square,
      `MemoryProofs.GJVerticalMatrix.quotientBlock_comp,
      `MemoryProofs.GJFaceGeometry.diamond]),
    (`MemoryProofs.GJVerticalMatrix.actual_induced, [`MemoryProofs.GJVerticalMatrix.boundary_square,
      `MemoryProofs.GJVerticalMatrix.boundary_support,
      `MemoryProofs.GJFlagRetraction.induced,
      `MemoryProofs.GJHorizontal.flag_equations,
      `MemoryProofs.GJVerticalMatrix.coordsNonempty]),
    (`MemoryProofs.GJVerticalMatrix.retained_count_actual, [`MemoryProofs.GJVerticalMatrix.local_card,
      `MemoryProofs.GJVerticalMatrix.sameCoordinates,
      `MemoryProofs.GJFlagRetraction.retained_count])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.GJHorizontalMaps.interval_i
#print axioms MemoryProofs.GJHorizontalMaps.interval_p
#print axioms MemoryProofs.GJHorizontalMaps.cube_i
#print axioms MemoryProofs.GJHorizontalMaps.cube_p
#print axioms MemoryProofs.GJHorizontalMaps.arbitrary_i
#print axioms MemoryProofs.GJHorizontalMaps.arbitrary_p
#print axioms MemoryProofs.GJHorizontalMaps.below_rank
#print axioms MemoryProofs.GJHorizontalMaps.includes
#print axioms MemoryProofs.GJHorizontalMaps.projects
#print axioms MemoryProofs.GJHorizontalMaps.flag_identifies
#print axioms MemoryProofs.GJHorizontalMaps.vertical_entry
#print axioms MemoryProofs.GJHorizontalMaps.withLower_spec
#print axioms MemoryProofs.GJHorizontalMaps.includes_chain
#print axioms MemoryProofs.GJHorizontalMaps.induced_eq
#print axioms MemoryProofs.GJHorizontalMaps.physical_boundary
#print axioms MemoryProofs.GJAnchoredFaces.liftShape_restrict
#print axioms MemoryProofs.GJAnchoredFaces.restrict_by_shape
#print axioms MemoryProofs.GJAnchoredFaces.shape_out
#print axioms MemoryProofs.GJAnchoredFaces.orbit_restrict
#print axioms MemoryProofs.GJAnchoredFaces.project_bijective
#print axioms MemoryProofs.GJAnchoredFaces.factorAt_bijective
#print axioms MemoryProofs.GJAnchoredFaces.fixed_edge
#print axioms MemoryProofs.GJAnchoredFaces.fixed_vertex
#print axioms MemoryProofs.GJAnchoredFaces.bool_ext
#print axioms MemoryProofs.GJAnchoredFaces.pinned_some
#print axioms MemoryProofs.GJAnchoredFaces.pinned_bijective
#print axioms MemoryProofs.GJAnchoredFaces.factorShape_frame
#print axioms MemoryProofs.GJAnchoredFaces.factor_triangle
#print axioms MemoryProofs.GJAnchoredFaces.anchor_restriction
#print axioms MemoryProofs.GJAnchoredFaces.anchor_shift_spec
#print axioms MemoryProofs.GJAnchoredFaces.lift_equals
#print axioms MemoryProofs.GJAnchoredFaces.anchor_shift_comp
#print axioms MemoryProofs.GJAnchoredFaces.lift_restrict
#print axioms MemoryProofs.GJAnchoredFaces.lifted_unchanged
#print axioms MemoryProofs.GJAnchoredBlocks.identity
#print axioms MemoryProofs.GJAnchoredBlocks.inverse_fits
#print axioms MemoryProofs.GJAnchoredBlocks.invertible
#print axioms MemoryProofs.GJAnchoredBlocks.transpose_change
#print axioms MemoryProofs.GJAnchoredBlocks.anchored_column
#print axioms MemoryProofs.GJAnchoredBlocks.frame_lifts
#print axioms MemoryProofs.GJAnchoredBlocks.anchored_displacement
#print axioms MemoryProofs.GJAnchoredBlocks.restriction_at_anchor
#print axioms MemoryProofs.GJAnchoredBlocks.encoderAt_factor
#print axioms MemoryProofs.GJAnchoredBlocks.encoderAt_injective
#print axioms MemoryProofs.GJAnchoredBlocks.contractionAt_d
#print axioms MemoryProofs.GJAnchoredFibers.blockDiagonal_vertical
#print axioms MemoryProofs.GJAnchoredFibers.anchored_square
#print axioms MemoryProofs.GJAnchoredFibers.actual_fiber_card
#print axioms MemoryProofs.GJAnchoredFibers.actual_blocks
#print axioms MemoryProofs.GJAnchoredFibers.actual_fiber_square
#print axioms MemoryProofs.GJAnchoredFibers.actual_entry

/- Verify that the horizontal boundary and anchored vertical fibers results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJHorizontalMaps.physical_boundary, [`MemoryProofs.GJHorizontalMaps.induced_eq,
      `MemoryProofs.GJHorizontalMaps.includes_chain,
      `MemoryProofs.GJHorizontalMaps.includes,
      `MemoryProofs.GJHorizontalMaps.cube_i,
      `MemoryProofs.GJVerticalMatrix.boundary_support]),
    (`MemoryProofs.GJHorizontalMaps.projects, [`MemoryProofs.GJHorizontalMaps.arbitrary_p,
      `MemoryProofs.GJHorizontalMaps.cube_p,
      `MemoryProofs.GJFlagRetraction.contraction]),
    (`MemoryProofs.GJAnchoredFaces.lifted_unchanged, [`MemoryProofs.GJAnchoredFaces.lift_restrict,
      `MemoryProofs.GJAnchoredFaces.anchor_shift_comp,
      `MemoryProofs.GJAnchoredFaces.project_bijective,
      `MemoryProofs.GJVerticalMatrix.shift_same]),
    (`MemoryProofs.GJAnchoredFibers.actualFiber, [`MemoryProofs.GJAnchoredFaces.factorAt_bijective,
      `MemoryProofs.GJAnchoredFaces.factor_triangle,
      `MemoryProofs.GJAnchoredFaces.chartIndex,
      `MemoryProofs.GJAnchoredFaces.pinned_bijective,
      `MemoryProofs.GJStar.actual_chart]),
    (`MemoryProofs.GJAnchoredFibers.actual_fiber_square, [`MemoryProofs.GJAnchoredFibers.anchored_square,
      `MemoryProofs.GJVerticalMatrix.boundary_square,
      `MemoryProofs.GJVerticalMatrix.boundary_support]),
    (`MemoryProofs.GJAnchoredBlocks.restriction_at_anchor, [`MemoryProofs.GJAnchoredBlocks.anchored_displacement,
      `MemoryProofs.GJAnchoredFaces.anchor_shift_comp,
      `MemoryProofs.GJVerticalMatrix.quotientBlock_mask]),
    (`MemoryProofs.GJAnchoredBlocks.transpose_change, [`MemoryProofs.GJStalkBlocks.block_comp,
      `MemoryProofs.GJAnchoredBlocks.inverse_fits]),
    (`MemoryProofs.GJAnchoredBlocks.contractionAt_d, [`MemoryProofs.GJAnchoredBlocks.encoderAt_injective,
      `MemoryProofs.GJAnchoredBlocks.encoderAt_factor,
      `MemoryProofs.GJAnchoredBlocks.anchored_column,
      `MemoryProofs.GJStar.restriction_row,
      `MemoryProofs.CSSAnchorSplit.vertical_matrix]),
    (`MemoryProofs.GJAnchoredFibers.actual_entry, [`MemoryProofs.GJAnchoredBlocks.restriction_at_anchor,
      `MemoryProofs.GJVerticalMatrix.coboundary])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.GJAnchorFrames.pinned_shape
#print axioms MemoryProofs.GJAnchorFrames.edgeAt_face
#print axioms MemoryProofs.GJAnchorFrames.normalized_vertex
#print axioms MemoryProofs.GJAnchorFrames.normalized_edge
#print axioms MemoryProofs.GJAnchorFrames.normalized_face
#print axioms MemoryProofs.GJAnchorFrames.part_shape
#print axioms MemoryProofs.GJAnchorFrames.part_lifted
#print axioms MemoryProofs.GJAnchorFrames.part_normalized
#print axioms MemoryProofs.GJAnchorFrames.endpoint_eq
#print axioms MemoryProofs.GJAnchorFrames.det_relative
#print axioms MemoryProofs.GJAnchorFrames.change_fits
#print axioms MemoryProofs.GJAnchorFrames.displacement_eq
#print axioms MemoryProofs.GJAnchorFrames.old_fits
#print axioms MemoryProofs.GJAnchorFrames.norm_fits
#print axioms MemoryProofs.GJAnchorFrames.transport_inverse
#print axioms MemoryProofs.GJAnchorFrames.conjugates_block
#print axioms MemoryProofs.GJAnchorFrames.untouched
#print axioms MemoryProofs.GJAnchorFrames.changed_anchor
#print axioms MemoryProofs.GJAnchorFrames.changed_displacement
#print axioms MemoryProofs.GJAnchorTensor.chart_apply
#print axioms MemoryProofs.GJAnchorTensor.topology_step
#print axioms MemoryProofs.GJAnchorTensor.atomEntry_same
#print axioms MemoryProofs.GJAnchorTensor.axis_value
#print axioms MemoryProofs.GJAnchorTensor.entry_cast
#print axioms MemoryProofs.GJAnchorTensor.normalized_entry
#print axioms MemoryProofs.GJAnchorTensor.sum_normalized
#print axioms MemoryProofs.GJAnchorTensor.matrix_inverse
#print axioms MemoryProofs.GJAnchorTensor.mul_left
#print axioms MemoryProofs.GJAnchorTensor.mul_right
#print axioms MemoryProofs.GJAnchorTensor.conjugation
#print axioms MemoryProofs.GJAnchorTensor.conjugation_eq
#print axioms MemoryProofs.GJAnchorLocalRetraction.shape_vertex
#print axioms MemoryProofs.GJAnchorLocalRetraction.shape_edge
#print axioms MemoryProofs.GJAnchorLocalRetraction.chosen_edge
#print axioms MemoryProofs.GJAnchorLocalRetraction.fromStandard_vertex
#print axioms MemoryProofs.GJAnchorLocalRetraction.fromStandard_edge
#print axioms MemoryProofs.GJAnchorLocalRetraction.vertex_grade
#print axioms MemoryProofs.GJAnchorLocalRetraction.edge_grade
#print axioms MemoryProofs.GJAnchorLocalRetraction.axis_matrix
#print axioms MemoryProofs.GJTensorRetraction.finite_graded
#print axioms MemoryProofs.GJTensorRetraction.finite_d
#print axioms MemoryProofs.GJAnchorRetraction.normal_d
#print axioms MemoryProofs.GJAnchorRetraction.normal_graded
#print axioms MemoryProofs.GJAnchorRetraction.pulled_d
#print axioms MemoryProofs.GJAnchorRetraction.onFiber_d
#print axioms MemoryProofs.GJAnchorRetraction.grade_eq_of_upper
#print axioms MemoryProofs.GJAnchorRetraction.matrix_support
#print axioms MemoryProofs.GJAnchorRetraction.factorNonzero
#print axioms MemoryProofs.GJAnchorRetraction.onFiber_graded
#print axioms MemoryProofs.GJAnchorRetraction.grade_formula
#print axioms MemoryProofs.GJVerticalRetraction.vContract_d
#print axioms MemoryProofs.GJVerticalRetraction.homology_grade
#print axioms MemoryProofs.GJVerticalRetraction.base_grade
#print axioms MemoryProofs.GJVerticalRetraction.horizontal_grade
#print axioms MemoryProofs.GJVerticalRetraction.horizontal_equations
#print axioms MemoryProofs.GJVerticalRetraction.induced
#print axioms MemoryProofs.GJFlagTransfer.transfer_pair
#print axioms MemoryProofs.GJFlagTransfer.transfer_reindexed
#print axioms MemoryProofs.GJFlagTransfer.toUpper_flag
#print axioms MemoryProofs.GJFlagTransfer.same_total
#print axioms MemoryProofs.GJFlagTransfer.actual_pair

/- Verify that the anchored tensor normalization and flag transfer results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJAnchorTensor.conjugation_eq, [`MemoryProofs.GJAnchorTensor.conjugation,
      `MemoryProofs.GJAnchorTensor.matrix_inverse,
      `MemoryProofs.GJAnchorTensor.sum_normalized,
      `MemoryProofs.GJAnchorTensor.topology_step,
      `MemoryProofs.GJAnchorFrames.conjugates_block,
      `MemoryProofs.GJAnchoredFibers.actual_entry]),
    (`MemoryProofs.GJAnchorLocalRetraction.axis_matrix, [`MemoryProofs.GJAnchoredBlocks.contractionAt_d,
      `MemoryProofs.GJAnchorFrames.normalized_edge,
      `MemoryProofs.GJAnchorLocalRetraction.chosen_edge]),
    (`MemoryProofs.GJAnchorRetraction.onFiber_d, [`MemoryProofs.GJTensorRetraction.finite_d,
      `MemoryProofs.GJTensorRetraction.basisChange,
      `MemoryProofs.GJAnchorTensor.conjugation_eq,
      `MemoryProofs.GJAnchorLocalRetraction.axis_matrix]),
    (`MemoryProofs.GJVerticalRetraction.induced, [`MemoryProofs.GJVerticalRetraction.vContract_d,
      `MemoryProofs.GJAnchoredFibers.actual_blocks,
      `MemoryProofs.GJAnchorRetraction.onFiber_graded,
      `MemoryProofs.GJAnchorRetraction.grade_formula,
      `MemoryProofs.CSSFlagGeometry.induced]),
    (`MemoryProofs.GJFlagTransfer.actual_pair, [`MemoryProofs.GJFlagTransfer.same_total,
      `MemoryProofs.GJFlagRetraction.differential,
      `MemoryProofs.GJVerticalMatrix.actual_induced,
      `MemoryProofs.GJVerticalRetraction.induced,
      `MemoryProofs.CSSFinitePerturbation.transfer_flag_homotopy])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.CSSTopKernel.mulVec_support
#print axioms MemoryProofs.CSSTopKernel.coordinates_apply
#print axioms MemoryProofs.CSSTopKernel.coordinates_symm
#print axioms MemoryProofs.CSSTopKernel.transported_apply
#print axioms MemoryProofs.CSSTopKernel.transported_symm
#print axioms MemoryProofs.CSSTopKernel.restrict_apply
#print axioms MemoryProofs.CSSTopKernel.coordinates_restrict
#print axioms MemoryProofs.GJDualStalk.block_left
#print axioms MemoryProofs.GJDualStalk.block_right
#print axioms MemoryProofs.GJDualStalk.graded_at
#print axioms MemoryProofs.GJDualStalk.restrict_entry
#print axioms MemoryProofs.GJDualStalk.restrict_grade
#print axioms MemoryProofs.GJDualStalk.restrict_nonincident
#print axioms MemoryProofs.GJDualStalk.restriction_comm
#print axioms MemoryProofs.GJDualStalk.restriction_apply
#print axioms MemoryProofs.GJDualStalk.b_block
#print axioms MemoryProofs.GJDualStalk.b_block_nonincident
#print axioms MemoryProofs.GJDualStalk.basisAt_apply
#print axioms MemoryProofs.GJDualStalk.basisAt_symm
#print axioms MemoryProofs.GJDualStalk.forget_injective
#print axioms MemoryProofs.GJDualStalk.restriction_at_incidence
#print axioms MemoryProofs.GJDualStalk.restriction_zero
#print axioms MemoryProofs.GJDualStalk.restriction_matrix
#print axioms MemoryProofs.GJDualStalk.global_intertwines
#print axioms MemoryProofs.GJDualStalk.conjugacy
#print axioms MemoryProofs.GJDualStalk.b_reverses_degree
#print axioms MemoryProofs.GJDualStalk.matrix_conjugacy
#print axioms MemoryProofs.GJDualAxis.output_grade
#print axioms MemoryProofs.GJDualAxis.axis_output
#print axioms MemoryProofs.GJDualAxis.top_tests
#print axioms MemoryProofs.GJDualAxis.edge_weighted_test
#print axioms MemoryProofs.GJDualAxis.edge_projective_dual
#print axioms MemoryProofs.GJDualAxis.message_test
#print axioms MemoryProofs.GJDualAxis.pinned_axis_projective
#print axioms MemoryProofs.GJDualAxis.fixed_direction
#print axioms MemoryProofs.GJDualAxis.normalized_top
#print axioms MemoryProofs.GJDualAxis.actual_dual_tests
#print axioms MemoryProofs.CSSFlagHomology.cycle_composite
#print axioms MemoryProofs.GJFlagHomology.physical_square
#print axioms MemoryProofs.GJFlagHomology.b_square
#print axioms MemoryProofs.GJFlagHomology.operator_square
#print axioms MemoryProofs.GJFlagHomology.coboundary_square

/- Verify that the actual dual-stalk coordinates, the coboundary and total homology results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJDualStalk.basisAt_apply, [`MemoryProofs.CSSTopKernel.coordinates,
      `MemoryProofs.CSSTopKernel.transported_apply,
      `MemoryProofs.GJAnchorRetraction.onFiber_d]),
    (`MemoryProofs.GJDualStalk.matrix_conjugacy, [`MemoryProofs.GJDualStalk.global_intertwines,
      `MemoryProofs.GJDualStalk.restrictFlag,
      `MemoryProofs.GJDualStalk.restriction_comm,
      `MemoryProofs.GJDualStalk.restriction_matrix,
      `MemoryProofs.GJDualStalk.b_block]),
    (`MemoryProofs.GJDualAxis.actual_dual_tests, [`MemoryProofs.GJAnchorTensor.conjugation,
      `MemoryProofs.GJAnchorTensor.matrix_inverse,
      `MemoryProofs.GJDualAxis.top_tests,
      `MemoryProofs.GJDualAxis.axis_output,
      `MemoryProofs.GJAnchorRetraction.grade_formula]),
    (`MemoryProofs.GJDualAxis.pinned_axis_projective, [`MemoryProofs.GJAnchoredBlocks.encoderAt_factor,
      `MemoryProofs.GJAnchorLocalRetraction.axis_matrix,
      `MemoryProofs.GJDualAxis.message_test,
      `MemoryProofs.GJDualAxis.edge_weighted_test]),
    (`MemoryProofs.GJDualStalk.b_reverses_degree, [`MemoryProofs.GJDualStalk.b_block_nonincident,
      `MemoryProofs.GJFaceGeometry.rank_step]),
    (`MemoryProofs.GJFlagHomology.actualHomology, [`MemoryProofs.GJHorizontalMaps.physical_boundary,
      `MemoryProofs.GJFlagTransfer.actual_pair,
      `MemoryProofs.GJDualStalk.global_intertwines,
      `MemoryProofs.GJFlagHomology.coboundary_square,
      `MemoryProofs.CSSFlagHomology.cycle_composite,
      `MemoryProofs.CSSFlagHomology.transport])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.CSSMatrixDegree.HasDegree.zero
#print axioms MemoryProofs.CSSMatrixDegree.HasDegree.one
#print axioms MemoryProofs.CSSMatrixDegree.HasDegree.add
#print axioms MemoryProofs.CSSMatrixDegree.HasDegree.nonzero_factor
#print axioms MemoryProofs.CSSMatrixDegree.HasDegree.mul
#print axioms MemoryProofs.CSSMatrixDegree.HasDegree.transpose
#print axioms MemoryProofs.CSSMatrixDegree.HasDegree.submatrix
#print axioms MemoryProofs.CSSMatrixDegree.HasDegree.sum
#print axioms MemoryProofs.CSSMatrixDegree.HasDegree.pow_zero_degree
#print axioms MemoryProofs.CSSMatrixDegree.HasDegree.kron
#print axioms MemoryProofs.CSSMatrixDegree.HasDegree.block
#print axioms MemoryProofs.CSSMatrixDegree.Exact.p
#print axioms MemoryProofs.CSSMatrixDegree.Exact.tensor
#print axioms MemoryProofs.CSSMatrixDegree.Exact.coefficients
#print axioms MemoryProofs.GJLocalFlagDegree.permute_exact
#print axioms MemoryProofs.GJLocalFlagDegree.basisChange_exact
#print axioms MemoryProofs.GJLocalFlagDegree.finite_exact
#print axioms MemoryProofs.GJLocalFlagDegree.cell_exact
#print axioms MemoryProofs.GJLocalFlagDegree.cube_exact
#print axioms MemoryProofs.GJLocalFlagDegree.arbitrary_exact
#print axioms MemoryProofs.GJLocalFlagDegree.horizontal_local
#print axioms MemoryProofs.GJLocalFlagDegree.horizontal_global_h
#print axioms MemoryProofs.GJLocalFlagDegree.axis_exact
#print axioms MemoryProofs.GJLocalFlagDegree.normal_exact
#print axioms MemoryProofs.GJLocalFlagDegree.anchored_exact
#print axioms MemoryProofs.GJFlagDegree.grade_change
#print axioms MemoryProofs.GJFlagDegree.a_inclusion_degree
#print axioms MemoryProofs.GJFlagDegree.a_projection_degree
#print axioms MemoryProofs.GJFlagDegree.a_homotopy_degree
#print axioms MemoryProofs.GJFlagDegree.a_perturbation_degree
#print axioms MemoryProofs.GJFlagDegree.b_inclusion_degree
#print axioms MemoryProofs.GJFlagDegree.b_projection_degree
#print axioms MemoryProofs.GJFlagDegree.b_homotopy_degree
#print axioms MemoryProofs.GJFlagDegree.b_perturbation_degree
#print axioms MemoryProofs.GJFlagDegree.seriesA_degree
#print axioms MemoryProofs.GJFlagDegree.seriesB_degree
#print axioms MemoryProofs.GJFlagDegree.iA_degree
#print axioms MemoryProofs.GJFlagDegree.pA_degree
#print axioms MemoryProofs.GJFlagDegree.hA_degree
#print axioms MemoryProofs.GJFlagDegree.pB_degree
#print axioms MemoryProofs.GJFlagDegree.hB_degree
#print axioms MemoryProofs.GJFlagDegree.forward_degree
#print axioms MemoryProofs.GJFlagDegree.backward_degree
#print axioms MemoryProofs.GJFlagDegree.homA_degree
#print axioms MemoryProofs.GJFlagDegree.homB_degree
#print axioms MemoryProofs.GJFlagDegree.forward_complement
#print axioms MemoryProofs.GJFlagDegree.backward_complement
#print axioms MemoryProofs.GJFlagDegree.transfer_equations
#print axioms MemoryProofs.GJFlagDegree.physical_degree
#print axioms MemoryProofs.GJFlagDegree.dual_degree
#print axioms MemoryProofs.CSSDegreeHomology.slice_mul
#print axioms MemoryProofs.CSSDegreeHomology.cycle_composite
#print axioms MemoryProofs.CSSDegreeHomology.finrank_formula
#print axioms MemoryProofs.CSSDegreeHomology.slice_chain
#print axioms MemoryProofs.CSSDegreeHomology.slice_homotopy
#print axioms MemoryProofs.GJGradedHomology.physical_dimension
#print axioms MemoryProofs.CSSMatrixSupport.mem_rowSet
#print axioms MemoryProofs.CSSMatrixSupport.RowBound.all
#print axioms MemoryProofs.CSSMatrixSupport.RowBound.mono
#print axioms MemoryProofs.CSSMatrixSupport.RowBound.zero
#print axioms MemoryProofs.CSSMatrixSupport.RowBound.one
#print axioms MemoryProofs.CSSMatrixSupport.RowBound.add
#print axioms MemoryProofs.CSSMatrixSupport.RowBound.mul
#print axioms MemoryProofs.CSSMatrixSupport.RowBound.reindex
#print axioms MemoryProofs.CSSMatrixSupport.Bound.mono
#print axioms MemoryProofs.CSSMatrixSupport.Bound.of_card
#print axioms MemoryProofs.CSSMatrixSupport.Bound.zero
#print axioms MemoryProofs.CSSMatrixSupport.Bound.one
#print axioms MemoryProofs.CSSMatrixSupport.Bound.add
#print axioms MemoryProofs.CSSMatrixSupport.Bound.mul
#print axioms MemoryProofs.CSSMatrixSupport.Bound.pow
#print axioms MemoryProofs.CSSMatrixSupport.Bound.sum
#print axioms MemoryProofs.CSSMatrixSupport.Bound.submatrix
#print axioms MemoryProofs.CSSMatrixSupport.rowBlock
#print axioms MemoryProofs.CSSMatrixSupport.block
#print axioms MemoryProofs.GJFlagSupport.upper_blocks
#print axioms MemoryProofs.GJFlagSupport.stalk_card_le
#print axioms MemoryProofs.GJFlagSupport.anchor_card_le
#print axioms MemoryProofs.GJFlagSupport.anchor_retained_card_le
#print axioms MemoryProofs.GJFlagSupport.upper_card_le
#print axioms MemoryProofs.GJFlagSupport.upper_retained_card_le
#print axioms MemoryProofs.GJFlagSupport.a_bounds
#print axioms MemoryProofs.GJFlagSupport.b_bounds
#print axioms MemoryProofs.GJFlagSupport.perturbA_matches
#print axioms MemoryProofs.GJFlagSupport.perturbB_matches
#print axioms MemoryProofs.GJFlagSupport.perturbA_bound
#print axioms MemoryProofs.GJFlagSupport.perturbB_bound
#print axioms MemoryProofs.GJFlagSupport.seriesA_bound
#print axioms MemoryProofs.GJFlagSupport.seriesB_bound
#print axioms MemoryProofs.GJFlagSupport.transfer_support

/- Verify that the original transfers, degreewise homology and support bounds results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJFlagDegree.forward_complement, [`MemoryProofs.GJFlagDegree.forward_degree,
      `MemoryProofs.GJFlagDegree.grade_change,
      `MemoryProofs.GJFlagDegree.seriesB_degree,
      `MemoryProofs.GJLocalFlagDegree.anchored_exact,
      `MemoryProofs.GJHorizontalMaps.includes]),
    (`MemoryProofs.GJFlagDegree.backward_complement, [`MemoryProofs.GJFlagDegree.backward_degree,
      `MemoryProofs.GJFlagDegree.seriesA_degree,
      `MemoryProofs.GJFlagDegree.b_inclusion_degree,
      `MemoryProofs.GJHorizontalMaps.projects]),
    (`MemoryProofs.GJFlagDegree.homA_degree, [`MemoryProofs.GJFlagDegree.hB_degree,
      `MemoryProofs.GJLocalFlagDegree.anchored_exact,
      `MemoryProofs.CSSMatrixDegree.HasDegree.pow_zero_degree]),
    (`MemoryProofs.GJFlagDegree.homB_degree, [`MemoryProofs.GJFlagDegree.hA_degree,
      `MemoryProofs.GJLocalFlagDegree.horizontal_global_h,
      `MemoryProofs.GJLocalFlagDegree.cube_exact]),
    (`MemoryProofs.GJGradedHomology.actualDegreeHomology, [`MemoryProofs.CSSDegreeHomology.matrixEquivalence,
      `MemoryProofs.CSSDegreeHomology.slice_mul,
      `MemoryProofs.CSSDegreeHomology.cycle_composite,
      `MemoryProofs.GJFlagDegree.transfer_equations,
      `MemoryProofs.GJFlagTransfer.actual_pair,
      `MemoryProofs.GJFlagDegree.forward_degree]),
    (`MemoryProofs.GJGradedHomology.physical_dimension, [`MemoryProofs.CSSDegreeHomology.finrank_formula]),
    (`MemoryProofs.GJFlagSupport.transfer_support, [`MemoryProofs.GJFlagSupport.perturbA_matches,
      `MemoryProofs.GJFlagSupport.perturbB_matches,
      `MemoryProofs.GJAnchoredFibers.actual_fiber_card,
      `MemoryProofs.CSSMatrixSupport.Bound.mul,
      `MemoryProofs.CSSMatrixSupport.Bound.pow,
      `MemoryProofs.CSSMatrixSupport.block])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.MatrixRankReplay.Certificate.check_iff
#print axioms MemoryProofs.MatrixRankReplay.Certificate.rank_of_valid
#print axioms MemoryProofs.MatrixRankReplay.Certificate.rank_of_check
#print axioms MemoryProofs.GJChamberCounts.top_factor_card
#print axioms MemoryProofs.GJChamberCounts.top_over_card
#print axioms MemoryProofs.GJChamberCounts.face_count
#print axioms MemoryProofs.GJLayerCounts.primal_stalk_card
#print axioms MemoryProofs.GJLayerCounts.local_dual_card
#print axioms MemoryProofs.GJLayerCounts.dual_stalk_card
#print axioms MemoryProofs.GJLayerCounts.sum_by_mask
#print axioms MemoryProofs.GJLayerCounts.primal_count
#print axioms MemoryProofs.GJLayerCounts.dual_count
#print axioms MemoryProofs.GJLayerCounts.starSize_pos
#print axioms MemoryProofs.GJLayerCounts.normalized_counts
#print axioms MemoryProofs.GJMiddleHomology.degree_balance
#print axioms MemoryProofs.GJMiddleHomology.grade_bounds
#print axioms MemoryProofs.GJMiddleHomology.bottom_rank
#print axioms MemoryProofs.GJMiddleHomology.above_top_rank
#print axioms MemoryProofs.GJMiddleHomology.top_rank
#print axioms MemoryProofs.GJMiddleHomology.dual_top_bound
#print axioms MemoryProofs.GJMiddleHomology.middle_lower
#print axioms MemoryProofs.GJMiddleHomology.middle_exact
#print axioms MemoryProofs.GJMiddleHomology.euler_actual
#print axioms MemoryProofs.GJMiddleHomology.middle_of_certificates
#print axioms MemoryProofs.GJRateProfile.messages_le_length
#print axioms MemoryProofs.GJRateProfile.endpointRatio_le_one
#print axioms MemoryProofs.GJRateProfile.high_box_excluded
#print axioms MemoryProofs.GJRateProfile.asymmetric_arithmetic
#print axioms MemoryProofs.GJRateProfile.ladder_message
#print axioms MemoryProofs.GJRateProfile.ladder_small
#print axioms MemoryProofs.GJRateProfile.original_box_lower_nonpositive
#print axioms MemoryProofs.GJRateProfile.ladder_mixed_arithmetic
#print axioms MemoryProofs.GJShapePolynomial.product_formula
#print axioms MemoryProofs.GJShapePolynomial.coeff_masks
#print axioms MemoryProofs.GJShapePolynomial.mask_ratio_factor
#print axioms MemoryProofs.GJShapePolynomial.endpoint_edge_sum
#print axioms MemoryProofs.GJShapePolynomial.expand_four
#print axioms MemoryProofs.GJShapePolynomial.actual_coeff
#print axioms MemoryProofs.GJShapePolynomial.actual_expanded
#print axioms MemoryProofs.GJNormalizedHomology.dimensions
#print axioms MemoryProofs.GJNormalizedHomology.normalized_middle_lower
#print axioms MemoryProofs.GJNormalizedHomology.euler_factor
#print axioms MemoryProofs.GJBinaryHomology.binary_homology_dim
#print axioms MemoryProofs.GJBinaryHomology.actual_binary_dimension
#print axioms MemoryProofs.GJBinaryHomology.actual_chain_binary

/- Verify that the actual layer counts, endpoint profile, middle rank and binary restriction results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJChamberCounts.face_count, [`MemoryProofs.GJChamberCounts.topFlags,
      `MemoryProofs.GJChamberCounts.top_over_card,
      `MemoryProofs.GJAnchoredFaces.project_bijective,
      `MemoryProofs.GJAnchoredFaces.anchor_restriction]),
    (`MemoryProofs.GJLayerCounts.dual_count, [`MemoryProofs.GJLayerCounts.dual_stalk_card,
      `MemoryProofs.GJLayerCounts.local_dual_card,
      `MemoryProofs.GJTensor.transpose_nullity,
      `MemoryProofs.GJAnchoredBlocks.encoderAt_injective]),
    (`MemoryProofs.GJRateProfile.high_box_excluded, [`MemoryProofs.GJRateProfile.endpointRatio_le_one,
      `MemoryProofs.GJRateProfile.messages_le_length,
      `MemoryProofs.CSSProjectiveStalk.degrees]),
    (`MemoryProofs.GJRateProfile.ladder_mixed_arithmetic, [`MemoryProofs.GJRateProfile.ladder_small,
      `MemoryProofs.GJRateProfile.ladder_message,
      `MemoryProofs.GJRateProfile.asymmetric_arithmetic]),
    (`MemoryProofs.GJNormalizedHomology.euler_factor, [`MemoryProofs.GJNormalizedHomology.dimensions,
      `MemoryProofs.GJMiddleHomology.euler_actual,
      `MemoryProofs.GJLayerCounts.normalized_counts,
      `MemoryProofs.GJChamberCounts.face_count,
      `MemoryProofs.GJShapePolynomial.product_formula]),
    (`MemoryProofs.GJMiddleHomology.middle_lower, [`MemoryProofs.GJMiddleHomology.degree_balance,
      `MemoryProofs.GJMiddleHomology.dual_top_bound,
      `MemoryProofs.GJGradedHomology.actualDegreeHomology]),
    (`MemoryProofs.GJMiddleHomology.middle_of_certificates, [`MemoryProofs.GJMiddleHomology.middle_exact,
      `MemoryProofs.GJLayerCounts.primal_count,
      `MemoryProofs.MatrixRankReplay.Certificate.rank_of_valid]),
    (`MemoryProofs.GJBinaryHomology.actual_binary_dimension, [`MemoryProofs.GJBinaryHomology.binary_homology_dim,
      `MemoryProofs.GJBinaryHomology.binaryQuotient])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.GJComplement.inv_power
#print axioms MemoryProofs.GJComplement.crestriction_row
#print axioms MemoryProofs.GJComplement.mixed_comp
#print axioms MemoryProofs.GJMixedActual.quotientMap_comp
#print axioms MemoryProofs.GJMixedBlocks.encoderAt_factor
#print axioms MemoryProofs.GJMixedBlocks.encoderAt_orthogonal
#print axioms MemoryProofs.GJMixedActual.boundary_square
#print axioms MemoryProofs.GJMixedTensor.conjugation_eq
#print axioms MemoryProofs.GJMixedRetraction.anchored_exact
#print axioms MemoryProofs.GJMixedDual.matrix_conjugacy
#print axioms MemoryProofs.GJMixedHomology.actualDegreeHomology
#print axioms MemoryProofs.GJMixedNormalized.normalized_middle_lower
#print axioms MemoryProofs.GJMixedBinary.four_place_binary_rate
#print axioms MemoryProofs.GJMixedDual.restriction_at_incidence
#print axioms MemoryProofs.GJMixedRate.actual_middle_rate
#print axioms MemoryProofs.GJMixedBinary.actual_binary_dimension
#print axioms MemoryProofs.GJMixedBinary.actual_binary_rate

/- Verify that the mixed quotient through binary middle-degree bound results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.GJMixedBlocks.encoderAt_factor, [`MemoryProofs.GJMixedBlocks.weighted_column,
      `MemoryProofs.GJStar.restriction_row,
      `MemoryProofs.GJComplement.crestriction_row,
      `MemoryProofs.GJComplement.inv_power]),
    (`MemoryProofs.GJMixedBlocks.encoderAt_orthogonal, [`MemoryProofs.GJMixedBlocks.encoderAt_factor,
      `MemoryProofs.GJOrthogonal.ortho]),
    (`MemoryProofs.GJMixedActual.boundary_square, [`MemoryProofs.GJMixedActual.quotientMap_comp,
      `MemoryProofs.GJMixedActual.quotientMap_mask,
      `MemoryProofs.GJComplement.mixed_comp,
      `MemoryProofs.GJFaceGeometry.diamond]),
    (`MemoryProofs.GJMixedTensor.conjugation_eq, [`MemoryProofs.GJMixedTensor.actual_entry,
      `MemoryProofs.GJMixedBlocks.restriction_at_anchor,
      `MemoryProofs.GJAnchoredBlocks.anchored_displacement,
      `MemoryProofs.GJMixedBlocks.transpose_change]),
    (`MemoryProofs.GJMixedRetraction.anchored_exact, [`MemoryProofs.GJMixedLocal.axis_matrix,
      `MemoryProofs.GJMixedBlocks.encoderAt_factor,
      `MemoryProofs.GJMixedBlocks.encoderAt_injective,
      `MemoryProofs.GJMixedTensor.matrix_inverse]),
    (`MemoryProofs.GJMixedDual.matrix_conjugacy, [`MemoryProofs.GJMixedDual.global_intertwines,
      `MemoryProofs.GJMixedDual.restriction_comm,
      `MemoryProofs.GJMixedVertical.horizontal_equations,
      `MemoryProofs.GJMixedRetraction.onFiber_d,
      `MemoryProofs.GJMixedTensor.conjugation_eq]),
    (`MemoryProofs.GJMixedHomology.actualDegreeHomology, [`MemoryProofs.GJMixedDegree.transfer_equations,
      `MemoryProofs.GJMixedDegree.forward_degree,
      `MemoryProofs.GJMixedDegree.backward_degree,
      `MemoryProofs.GJMixedDegree.homA_degree,
      `MemoryProofs.GJMixedDegree.homB_degree,
      `MemoryProofs.GJMixedTransfer.physical_boundary,
      `MemoryProofs.GJMixedRetraction.onFiber_d]),
    (`MemoryProofs.GJMixedNormalized.normalized_middle_lower, [`MemoryProofs.GJMixedMiddle.middle_lower,
      `MemoryProofs.GJMixedCounts.local_dual_card,
      `MemoryProofs.GJMixedCounts.primal_count,
      `MemoryProofs.GJChamberCounts.face_count]),
    (`MemoryProofs.GJMixedBinary.four_place_binary_rate, [`MemoryProofs.GJRamification.four_places,
      `MemoryProofs.GJFaces.reps,
      `MemoryProofs.GJMixedRate.actual_middle_rate,
      `MemoryProofs.GJMixedNormalized.normalized_middle_lower,
      `MemoryProofs.GJMixedMiddle.dual_top_bound,
      `MemoryProofs.GJRateProfile.ladder_mixed_arithmetic,
      `MemoryProofs.GJBinaryHomology.binary_homology_dim])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.CSSTraceBinary.dual_transpose
#print axioms MemoryProofs.CSSPhysicalCylinder.homologyToB
#print axioms MemoryProofs.GJPhysicalCylinder.D_square
#print axioms MemoryProofs.GJPhysicalCylinder.actual_logical_dimension_formula
#print axioms MemoryProofs.GJPhysicalCylinder.four_place_raw_rate
#print axioms MemoryProofs.GJMixedSupport.transfer_support
#print axioms MemoryProofs.GJPhysicalCone.residual_onto
#print axioms MemoryProofs.GJPhysicalUpward.readout_kernel
#print axioms MemoryProofs.GJMeasuredCSS.four_place_measured_rate
#print axioms MemoryProofs.CSSTraceBinary.trace_dot
#print axioms MemoryProofs.CSSPhysicalCone.square
#print axioms MemoryProofs.CSSPhysicalCone.contracts
#print axioms MemoryProofs.GJPhysicalCylinder.actual_upward_covectors
#print axioms MemoryProofs.GJPhysicalCylinder.raw_rank_count
#print axioms MemoryProofs.GJPhysicalCylinder.raw_orthogonal
#print axioms MemoryProofs.GJPhysicalCylinder.qubit_count
#print axioms MemoryProofs.GJPhysicalCone.actual_upward_split
#print axioms MemoryProofs.GJPhysicalDownward.readout_kernel
#print axioms MemoryProofs.GJMeasuredCSS.orthogonal
#print axioms MemoryProofs.GJMeasuredCSS.measured_dimension
#print axioms MemoryProofs.GJMixedSupport.boundary_support

/- Verify that the stabilized cylinder and measured binary check results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.CSSTraceBinary.dual_transpose, [`MemoryProofs.CSSTraceBinary.dual_repr,
      `MemoryProofs.CSSTraceBinary.primal_repr,
      `MemoryProofs.CSSTraceBinary.dual_involution]),
    (`MemoryProofs.CSSPhysicalCylinder.homologyToB, [`MemoryProofs.CSSPhysicalCylinder.projectB,
      `MemoryProofs.CSSPhysicalCylinder.includeB,
      `MemoryProofs.CSSDegreeHomology.homologyEquiv]),
    (`MemoryProofs.GJPhysicalCylinder.D_square, [`MemoryProofs.GJPhysicalCylinder.coordinateWindow,
      `MemoryProofs.CSSPhysicalCylinder.square,
      `MemoryProofs.GJMixedDegree.transfer_equations]),
    (`MemoryProofs.GJPhysicalCylinder.actual_logical_dimension_formula, [`MemoryProofs.GJPhysicalCylinder.fieldHomology,
      `MemoryProofs.GJPhysicalCylinder.homologyA,
      `MemoryProofs.CSSPhysicalCylinder.homologyToB,
      `MemoryProofs.GJMixedHomology.actualDegreeHomology,
      `MemoryProofs.GJMixedBinary.actual_binary_dimension,
      `MemoryProofs.CSSTraceBinary.binaryHomology]),
    (`MemoryProofs.GJPhysicalCylinder.four_place_raw_rate, [`MemoryProofs.GJMixedBinary.four_place_binary_rate,
      `MemoryProofs.GJPhysicalCylinder.qubit_count,
      `MemoryProofs.GJPhysicalCylinder.actual_logical_dimension,
      `MemoryProofs.GJPhysicalCylinder.raw_orthogonal]),
    (`MemoryProofs.GJMixedSupport.transfer_support, [`MemoryProofs.GJMixedSupport.factor_card_le,
      `MemoryProofs.GJMixedSupport.stalk_card_le,
      `MemoryProofs.GJMixedCounts.local_dual_card,
      `MemoryProofs.GJMixedBlocks.encoderAt_factor,
      `MemoryProofs.GJMixedRetraction.onFiber_d]),
    (`MemoryProofs.GJPhysicalCone.residual_onto, [`MemoryProofs.CSSCylinderResidual.residual_lift,
      `MemoryProofs.CSSPhysicalCone.contracts,
      `MemoryProofs.CSSPhysicalCone.raw_contraction,
      `MemoryProofs.GJMixedDegree.transfer_equations]),
    (`MemoryProofs.GJPhysicalUpward.readout_kernel, [`MemoryProofs.GJPhysicalUpward.covector_kernel,
      `MemoryProofs.GJPhysicalUpward.up_conjugation,
      `MemoryProofs.GJPhysicalCone.cone_blocks,
      `MemoryProofs.GJPhysicalCone.splitReadout_kernel,
      `MemoryProofs.CSSPhysicalCylinder.upward_split,
      `MemoryProofs.CSSReadoutRows.transpose_kernel_conjugate]),
    (`MemoryProofs.GJMeasuredCSS.four_place_measured_rate, [`MemoryProofs.GJPhysicalCylinder.four_place_raw_rate,
      `MemoryProofs.GJMeasuredCSS.measured_dimension,
      `MemoryProofs.GJMeasuredCSS.orthogonal,
      `MemoryProofs.GJPhysicalDownward.readout_kernel,
      `MemoryProofs.GJPhysicalUpward.readout_kernel])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.CSSCharacterRows.weight_and_degree
#print axioms MemoryProofs.CSSCharacterRows.count_actual_rows
#print axioms MemoryProofs.GJCharacterChecks.orthogonal
#print axioms MemoryProofs.GJPhysicalSupport.measured_X_support
#print axioms MemoryProofs.GJPhysicalSupport.measured_Z_support
#print axioms MemoryProofs.GJCharacterFamily.four_place_character_family
#print axioms MemoryProofs.GJCharacterFamily.X_energy
#print axioms MemoryProofs.GJCharacterFamily.lift_downward
#print axioms MemoryProofs.GJCharacterFamily.four_place_character_and_moves
#print axioms MemoryProofs.GJCharacterFamily.lift_upward
#print axioms MemoryProofs.GJCharacterFamily.Z_energy
#print axioms MemoryProofs.GJCharacterChecks.dimension
#print axioms MemoryProofs.GJDownwardMove.readout_effect
#print axioms MemoryProofs.GJUpwardMove.split_effect
#print axioms MemoryProofs.GJUpwardMove.move_support
#print axioms MemoryProofs.GJCharacterFamily.X_support
#print axioms MemoryProofs.GJCharacterFamily.Z_support

/- Verify that the tagged character check and physical move results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.CSSCharacterRows.weight_and_degree, [`MemoryProofs.CSSCharacterRows.row_bound,
      `MemoryProofs.CSSCharacterRows.col_bound,
      `MemoryProofs.CSSCharacterRows.tag_count,
      `MemoryProofs.CSSCharacterRows.rows]),
    (`MemoryProofs.CSSCharacterRows.count_actual_rows, [`MemoryProofs.CSSCharacterRows.evaluation,
      `MemoryProofs.CSSFaceCharacters.characterEnergy]),
    (`MemoryProofs.GJCharacterChecks.orthogonal, [`MemoryProofs.GJCharacterChecks.x_kernel,
      `MemoryProofs.GJCharacterChecks.z_kernel,
      `MemoryProofs.CSSCharacterRows.same_kernel,
      `MemoryProofs.GJMeasuredCSS.orthogonal]),
    (`MemoryProofs.GJPhysicalSupport.measured_X_support, [`MemoryProofs.GJPhysicalSupport.measured_X_matrix,
      `MemoryProofs.GJPhysicalSupport.plus_action,
      `MemoryProofs.GJPhysicalSupport.toPhysical_matrix,
      `MemoryProofs.GJPhysicalSupport.residualDisk,
      `MemoryProofs.GJPhysicalSupport.cone_H_support,
      `MemoryProofs.CSSTraceBinary.dual]),
    (`MemoryProofs.GJPhysicalSupport.measured_Z_support, [`MemoryProofs.GJPhysicalSupport.minus_matrix,
      `MemoryProofs.GJPhysicalSupport.minus_support,
      `MemoryProofs.GJPhysicalSupport.binary_support,
      `MemoryProofs.GJMixedSupport.transfer_support]),
    (`MemoryProofs.GJCharacterFamily.four_place_character_family, [`MemoryProofs.GJMeasuredCSS.four_place_measured_rate,
      `MemoryProofs.GJCharacterFamily.X_support,
      `MemoryProofs.GJCharacterFamily.Z_support,
      `MemoryProofs.GJCharacterChecks.dimension,
      `MemoryProofs.GJCharacterChecks.x_width,
      `MemoryProofs.GJCharacterChecks.z_width]),
    (`MemoryProofs.GJCharacterFamily.X_energy, [`MemoryProofs.CSSCharacterRows.count_actual_rows,
      `MemoryProofs.CSSCharacterRows.exact_energy,
      `MemoryProofs.CSSFaceCharacters.energy_eq_faces]),
    (`MemoryProofs.GJCharacterFamily.lift_downward, [`MemoryProofs.GJDownwardMove.binary_readout_effect,
      `MemoryProofs.GJDownwardMove.lift_field_support,
      `MemoryProofs.CSSBlockSupport.vector_support]),
    (`MemoryProofs.GJCharacterFamily.four_place_character_and_moves, [`MemoryProofs.GJCharacterFamily.four_place_character_family,
      `MemoryProofs.GJCharacterFamily.move_claim,
      `MemoryProofs.GJDownwardMove.binary_lift_support,
      `MemoryProofs.GJUpwardMove.binary_lift_support,
      `MemoryProofs.GJUpwardMove.binary_readout_effect,
      `MemoryProofs.GJUpwardMove.into_inverse]),
    (`MemoryProofs.GJCharacterFamily.lift_upward, [`MemoryProofs.GJUpwardMove.binary_readout_effect,
      `MemoryProofs.GJUpwardMove.split_effect,
      `MemoryProofs.GJPhysicalCone.identity_three,
      `MemoryProofs.GJPhysicalCone.residualSplit,
      `MemoryProofs.CSSBlockSupport.vector_support]),
    (`MemoryProofs.GJCharacterFamily.Z_energy, [`MemoryProofs.CSSCharacterRows.count_actual_rows,
      `MemoryProofs.CSSFaceCharacters.energy_eq_faces])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.CSSPhysicalTransfer.distance_of_projection
#print axioms MemoryProofs.GJCoreProjections.minus_boundary_of_trivial_core
#print axioms MemoryProofs.GJCylinderCochain.down_conjugation
#print axioms MemoryProofs.GJCylinderCochain.plus_boundary_of_trivial_core
#print axioms MemoryProofs.GJPhysicalDistance.minus_distance
#print axioms MemoryProofs.GJPhysicalDistance.plus_distance
#print axioms MemoryProofs.GJPhysicalDistance.four_place_distance
#print axioms MemoryProofs.GJResidualDescent.downward_face
#print axioms MemoryProofs.GJResidualDescent.upward_face

/- Verify that the stabilizer reflection, distance transfer and residual descent results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.CSSPhysicalTransfer.distance_of_projection, [`MemoryProofs.CSSPhysicalTransfer.image_iff_rows,
      `MemoryProofs.CSSPhysicalTransfer.weight_support]),
    (`MemoryProofs.GJCoreProjections.minus_boundary_of_trivial_core, [`MemoryProofs.GJPhysicalDownward.readout_kernel,
      `MemoryProofs.GJPhysicalCylinder.D3,
      `MemoryProofs.GJCoreProjections.minus_core_action]),
    (`MemoryProofs.GJCylinderCochain.down_conjugation, [`MemoryProofs.GJPhysicalCone.cone_blocks,
      `MemoryProofs.CSSDegreeHomology.slice_homotopy,
      `MemoryProofs.GJPhysicalCylinder.D2,
      `MemoryProofs.GJUpwardMove.intoSplit]),
    (`MemoryProofs.GJCylinderCochain.plus_boundary_of_trivial_core, [`MemoryProofs.GJCylinderCochain.down_conjugation,
      `MemoryProofs.GJPhysicalCone.splitReadout_kernel,
      `MemoryProofs.CSSPhysicalCone.split_identity,
      `MemoryProofs.GJUpwardMove.into_inverse]),
    (`MemoryProofs.GJPhysicalDistance.minus_distance, [`MemoryProofs.GJCoreProjections.minus_boundary_of_trivial_core,
      `MemoryProofs.GJCoreProjections.minus_binary_support,
      `MemoryProofs.GJCharacterChecks.x_kernel,
      `MemoryProofs.CSSPhysicalTransfer.transpose_image_of_kernel_le,
      `MemoryProofs.CSSPhysicalTransfer.distance_of_projection]),
    (`MemoryProofs.GJPhysicalDistance.plus_distance, [`MemoryProofs.GJCylinderCochain.plus_boundary_of_trivial_core,
      `MemoryProofs.GJCoreProjections.plus_binary_support,
      `MemoryProofs.CSSTraceBinary.dual_transpose,
      `MemoryProofs.GJCharacterChecks.z_kernel,
      `MemoryProofs.CSSPhysicalTransfer.transpose_image_of_kernel_le]),
    (`MemoryProofs.GJPhysicalDistance.four_place_distance, [`MemoryProofs.GJCharacterFamily.four_place_character_and_moves,
      `MemoryProofs.GJPhysicalDistance.minus_distance,
      `MemoryProofs.GJPhysicalDistance.plus_distance]),
    (`MemoryProofs.GJResidualDescent.downward_face, [`MemoryProofs.CSSCharacterDescent.bounded_clears,
      `MemoryProofs.CSSFaceCharacters.clearing_face,
      `MemoryProofs.GJDownwardMove.readout_effect,
      `MemoryProofs.GJCharacterChecks.z_width]),
    (`MemoryProofs.GJResidualDescent.upward_face, [`MemoryProofs.CSSCharacterDescent.bounded_clears,
      `MemoryProofs.CSSCharacterRows.count_actual_rows,
      `MemoryProofs.GJUpwardMove.binary_readout_effect,
      `MemoryProofs.GJCharacterChecks.x_width])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.CSSLocalSyndrome.listed_energy
#print axioms MemoryProofs.CSSLocalSyndrome.assembled_representative
#print axioms MemoryProofs.CSSLocalSyndrome.character_transfer
#print axioms MemoryProofs.CSSLocalSyndrome.local_energy_safe
#print axioms MemoryProofs.GJReadoutAssembly.down_core_effect
#print axioms MemoryProofs.GJReadoutAssembly.up_core_effect
#print axioms MemoryProofs.GJLocalSoundness.downward
#print axioms MemoryProofs.GJLocalSoundness.upward
#print axioms MemoryProofs.GJLocalSoundness.safe_small_band
#print axioms MemoryProofs.GJLocalSoundness.four_place_local_soundness
#print axioms MemoryProofs.GJCoreMoveEnergy.downward_core_move
#print axioms MemoryProofs.GJCoreMoveEnergy.upward_core_move

/- Verify that the syndrome representatives, repeated-row soundness and core moves results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.CSSLocalSyndrome.listed_energy, [`MemoryProofs.CSSCharacterRows.count_actual_rows,
      `MemoryProofs.CSSCharacterRows.exact_energy]),
    (`MemoryProofs.CSSLocalSyndrome.assembled_representative, [`MemoryProofs.BinarySection.attained,
      `MemoryProofs.CSSPhysicalTransfer.weight_support,
      `MemoryProofs.CSSLocalSyndrome.weight_add,
      `MemoryProofs.CSSLocalSyndrome.weight_pull]),
    (`MemoryProofs.CSSLocalSyndrome.character_transfer, [`MemoryProofs.CSSLocalSyndrome.assembled_representative,
      `MemoryProofs.CSSLocalSyndrome.same_listed_syndrome,
      `MemoryProofs.CSSLocalSyndrome.syndrome_weight_from_rows,
      `MemoryProofs.CSSLocalSyndrome.local_sound_of_representatives]),
    (`MemoryProofs.CSSLocalSyndrome.local_energy_safe, [`MemoryProofs.BinarySection.safe_of_kernel_dist,
      `MemoryProofs.CSSLocalSyndrome.LocalSound]),
    (`MemoryProofs.GJReadoutAssembly.down_core_effect, [`MemoryProofs.GJDownwardMove.readout_effect,
      `MemoryProofs.CSSTraceBinary.encode_mulVec]),
    (`MemoryProofs.GJReadoutAssembly.up_core_effect, [`MemoryProofs.GJUpwardMove.into_inverse,
      `MemoryProofs.GJReadoutAssembly.upCoreField,
      `MemoryProofs.CSSTraceBinary.encode_mulVec]),
    (`MemoryProofs.GJLocalSoundness.downward, [`MemoryProofs.CSSLocalSyndrome.character_transfer,
      `MemoryProofs.GJCoreProjections.minus_binary_support,
      `MemoryProofs.GJReadoutAssembly.down_projection,
      `MemoryProofs.GJReadoutAssembly.down_core_effect,
      `MemoryProofs.GJReadoutAssembly.down_residual_effect,
      `MemoryProofs.GJResidualDescent.down_support]),
    (`MemoryProofs.GJLocalSoundness.upward, [`MemoryProofs.CSSLocalSyndrome.character_transfer,
      `MemoryProofs.GJCoreProjections.plus_binary_support,
      `MemoryProofs.GJReadoutAssembly.up_projection,
      `MemoryProofs.GJReadoutAssembly.up_core_effect,
      `MemoryProofs.GJReadoutAssembly.up_residual_effect,
      `MemoryProofs.GJUpwardMove.binary_lift_support]),
    (`MemoryProofs.GJLocalSoundness.safe_small_band, [`MemoryProofs.CSSLocalSyndrome.local_energy_safe,
      `MemoryProofs.GJLocalSoundness.downward,
      `MemoryProofs.GJLocalSoundness.upward]),
    (`MemoryProofs.GJLocalSoundness.four_place_local_soundness, [`MemoryProofs.GJPhysicalDistance.four_place_distance,
      `MemoryProofs.GJLocalSoundness.soundness_transfer,
      `MemoryProofs.GJLocalSoundness.downward,
      `MemoryProofs.GJLocalSoundness.upward]),
    (`MemoryProofs.GJCoreMoveEnergy.downward_core_move, [`MemoryProofs.CSSCoreMoveEnergy.transport,
      `MemoryProofs.CSSLocalSyndrome.listed_energy,
      `MemoryProofs.GJReadoutAssembly.down_core_effect,
      `MemoryProofs.GJReadoutAssembly.down_projection]),
    (`MemoryProofs.GJCoreMoveEnergy.upward_core_move, [`MemoryProofs.CSSCoreMoveEnergy.transport,
      `MemoryProofs.CSSLocalSyndrome.listed_energy,
      `MemoryProofs.GJReadoutAssembly.up_core_effect,
      `MemoryProofs.GJReadoutAssembly.up_projection])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.CSSSyndromePath.minWeight_add
#print axioms MemoryProofs.CSSSyndromePath.local_sound_at
#print axioms MemoryProofs.CSSSyndromePath.reachable_bounds
#print axioms MemoryProofs.CSSSyndromePath.safe_of_within
#print axioms MemoryProofs.CSSSyndromePath.crossing_energy
#print axioms MemoryProofs.CSSSyndromePath.first_crossing
#print axioms MemoryProofs.GJSyndromePath.safe_component
#print axioms MemoryProofs.GJSyndromePath.safe_zero_component
#print axioms MemoryProofs.GJSyndromePath.decoded_zero_component
#print axioms MemoryProofs.GJSyndromePath.first_barrier_from_zero
#print axioms MemoryProofs.GJSyndromePath.four_place_zero_component

/- Verify that the reachable syndrome components, crossing energy and decoded columns results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.CSSSyndromePath.minWeight_add, [`MemoryProofs.CSSSyndromePath.minWeight_attained,
      `MemoryProofs.CSSSyndromePath.minWeight_le,
      `MemoryProofs.CSSLocalSyndrome.weight_add]),
    (`MemoryProofs.CSSSyndromePath.local_sound_at, [`MemoryProofs.CSSSyndromePath.minWeight_attained,
      `MemoryProofs.CSSSyndromePath.minWeight_eq,
      `MemoryProofs.CSSLocalSyndrome.LocalSound]),
    (`MemoryProofs.CSSSyndromePath.reachable_bounds, [`MemoryProofs.CSSSyndromePath.step_within,
      `MemoryProofs.CSSSyndromePath.minWeight_add,
      `MemoryProofs.CSSSyndromePath.local_sound_at]),
    (`MemoryProofs.CSSSyndromePath.safe_of_within, [`MemoryProofs.CSSFrame.safe_of_sectors,
      `MemoryProofs.BinarySection.support_syndrome,
      `MemoryProofs.CSSSyndromePath.minWeight_attained]),
    (`MemoryProofs.CSSSyndromePath.crossing_energy, [`MemoryProofs.CSSSyndromePath.step_within,
      `MemoryProofs.CSSSyndromePath.local_sound_at]),
    (`MemoryProofs.CSSSyndromePath.first_crossing, [`MemoryProofs.CSSSyndromePath.crossing_energy,
      `MemoryProofs.CSSSyndromePath.Within]),
    (`MemoryProofs.GJSyndromePath.safe_component, [`MemoryProofs.GJLocalSoundness.soundness_transfer,
      `MemoryProofs.CSSSyndromePath.reachable_bounds,
      `MemoryProofs.CSSSyndromePath.safe_of_within]),
    (`MemoryProofs.GJSyndromePath.safe_zero_component, [`MemoryProofs.GJSyndromePath.safe_component,
      `MemoryProofs.CSSSyndromePath.zero_within,
      `MemoryProofs.CSSSyndromePath.sector_cap_of_total]),
    (`MemoryProofs.GJSyndromePath.decoded_zero_component, [`MemoryProofs.GJSyndromePath.safe_zero_component,
      `MemoryProofs.DecodedSafety.safe_word]),
    (`MemoryProofs.GJSyndromePath.first_barrier_from_zero, [`MemoryProofs.CSSSyndromePath.first_crossing,
      `MemoryProofs.CSSSyndromePath.crossing_above_cap,
      `MemoryProofs.GJLocalSoundness.soundness_transfer]),
    (`MemoryProofs.GJSyndromePath.four_place_zero_component, [`MemoryProofs.GJLocalSoundness.four_place_local_soundness,
      `MemoryProofs.GJSyndromePath.zero_component_claim,
      `MemoryProofs.GJSyndromePath.safe_zero_component])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.CSSPathPauli.word_steps
#print axioms MemoryProofs.CSSPathPauli.patch_steps
#print axioms MemoryProofs.CSSPathPauli.patch_product_steps
#print axioms MemoryProofs.CSSComponentCompression.disconnected_entry
#print axioms MemoryProofs.CSSComponentCompression.compressed_commute
#print axioms MemoryProofs.CSSComponentCompression.compressed_product
#print axioms MemoryProofs.CSSComponentCompression.compressed_exp
#print axioms MemoryProofs.CSSComponentLeakage.weighted_telescope
#print axioms MemoryProofs.CSSComponentLeakage.disconnected_bound
#print axioms MemoryProofs.GJComponentOperators.rows_orthogonal
#print axioms MemoryProofs.GJComponentOperators.physical_patch_steps
#print axioms MemoryProofs.GJComponentOperators.physical_pre_post_steps
#print axioms MemoryProofs.GJComponentOperators.compressed_tensor_exp
#print axioms MemoryProofs.GJComponentOperators.physical_high_exit
#print axioms MemoryProofs.GJComponentOperators.physical_disconnected_bound
#print axioms MemoryProofs.GJComponentOperators.physical_component_safe

/- Verify that the physical entries, component compression and high-band return results use their stated constructions. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.CSSPathPauli.word_steps, [`MemoryProofs.CSSPathPauli.word_deltas,
      `MemoryProofs.CSSConePauli.word_entry,
      `MemoryProofs.CSSDecodedPauli.decoded_shift]),
    (`MemoryProofs.CSSPathPauli.patch_steps, [`MemoryProofs.CSSConePauli.patch_expansion,
      `MemoryProofs.CSSConePauli.patch_word_eq,
      `MemoryProofs.CSSConePauli.patch_word_weight,
      `MemoryProofs.CSSPathPauli.word_steps]),
    (`MemoryProofs.CSSPathPauli.patch_product_steps, [`MemoryProofs.CSSPathPauli.patch_steps,
      `MemoryProofs.PacketSupport.mono]),
    (`MemoryProofs.CSSComponentCompression.disconnected_entry, [`MemoryProofs.CSSComponentCompression.component_step,
      `MemoryProofs.CSSSyndromePath.Reaches]),
    (`MemoryProofs.CSSComponentCompression.compressed_commute, [`MemoryProofs.CSSComponentCompression.step_reverse,
      `MemoryProofs.CSSComponentCompression.disconnected_entry,
      `MemoryProofs.CSSComponentCompression.select_entry]),
    (`MemoryProofs.CSSComponentCompression.compressed_product, [`MemoryProofs.CSSComponentCompression.compressed_commute]),
    (`MemoryProofs.CSSComponentCompression.compressed_exp, [`MemoryProofs.CSSComponentCompression.compressed_commute]),
    (`MemoryProofs.CSSComponentLeakage.weighted_telescope, [`MemoryProofs.CSSComponentLeakage.compress_norm,
      `MemoryProofs.CSSComponentCompression.selector_square,
      `MemoryProofs.CSSComponentCompression.selector_compl]),
    (`MemoryProofs.CSSComponentLeakage.disconnected_bound, [`MemoryProofs.CSSComponentLeakage.weighted_telescope,
      `MemoryProofs.CSSComponentCompression.compressed_commute]),
    (`MemoryProofs.GJComponentOperators.rows_orthogonal, [`MemoryProofs.GJCharacterChecks.orthogonal]),
    (`MemoryProofs.GJComponentOperators.physical_patch_steps, [`MemoryProofs.CSSPathPauli.patch_steps,
      `MemoryProofs.CSSComponentCompression.step_swap,
      `MemoryProofs.GJComponentOperators.physicalBasis,
      `MemoryProofs.CSSSyndromeBasis.labeledBasis]),
    (`MemoryProofs.GJComponentOperators.physical_pre_post_steps, [`MemoryProofs.CSSPathPauli.patch_product_steps,
      `MemoryProofs.CSSComponentCompression.step_swap]),
    (`MemoryProofs.GJComponentOperators.compressed_tensor_exp, [`MemoryProofs.GJComponentOperators.finite_tensor_steps,
      `MemoryProofs.CSSComponentCompression.compressed_exp,
      `MemoryProofs.CSSComponentCompression.LocalEntries.diagonal]),
    (`MemoryProofs.GJComponentOperators.physical_high_exit, [`MemoryProofs.GJComponentOperators.physical_patch_steps,
      `MemoryProofs.CSSComponentCompression.exit_through_high]),
    (`MemoryProofs.GJComponentOperators.physical_disconnected_bound, [`MemoryProofs.GJComponentOperators.physical_patch_steps,
      `MemoryProofs.CSSComponentLeakage.disconnected_bound]),
    (`MemoryProofs.GJComponentOperators.physical_component_safe, [`MemoryProofs.GJSyndromePath.safe_zero_component,
      `MemoryProofs.GJComponentOperators.physicalLabel])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.CompressionDuhamel.interaction_identity
#print axioms MemoryProofs.CompressionDuhamel.projected_error
#print axioms MemoryProofs.CompressionDuhamel.projected_error_squared
#print axioms MemoryProofs.CompressionReturn.backwards_error
#print axioms MemoryProofs.CompressionReturn.high_amplitude_linear
#print axioms MemoryProofs.CompressionReturn.projected_return_quadratic
#print axioms MemoryProofs.CompressionReturn.disconnected_error
#print axioms MemoryProofs.CompressionReturn.disconnected_integral
#print axioms MemoryProofs.CompressionReturn.disconnected_integral_squared
#print axioms MemoryProofs.CompressionReference.vector_projected_error
#print axioms MemoryProofs.CompressionReference.vector_projected_error_squared
#print axioms MemoryProofs.CompressionReference.reference_projected_error
#print axioms MemoryProofs.CompressionReference.reference_projected_error_squared
#print axioms MemoryProofs.GJContinuousReturn.physical_return
#print axioms MemoryProofs.GJContinuousReturn.tensor_return
#print axioms MemoryProofs.CompressionReference.lift_norm_le
#print axioms MemoryProofs.GJContinuousReturn.physical_adjoint
/- Verify that the continuous evolution and physical return bounds use the explicit propagator and support arguments. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.CompressionDuhamel.interaction_identity, [`MemoryProofs.SwapTransport.hold,
      `MemoryProofs.SwapTransport.rightColumn,
      `MemoryProofs.CompressionDuhamel.complement_idempotent]),
    (`MemoryProofs.CompressionDuhamel.projected_error, [`MemoryProofs.CompressionDuhamel.interaction_identity,
      `MemoryProofs.SwapTransport.hold]),
    (`MemoryProofs.CompressionDuhamel.projected_error_squared, [`MemoryProofs.CompressionDuhamel.projected_error,
      `MemoryProofs.CompressionDuhamel.integral_square_bound]),
    (`MemoryProofs.CompressionReturn.backwards_error, [`MemoryProofs.CompressionReturn.evolution_neg,
      `MemoryProofs.CompressionDuhamel.projected_error]),
    (`MemoryProofs.CompressionReturn.high_amplitude_linear, [`MemoryProofs.CompressionDuhamel.projected_error,
      `MemoryProofs.CompressionDuhamel.projection_norm]),
    (`MemoryProofs.CompressionReturn.projected_return_quadratic, [`MemoryProofs.CompressionReturn.high_amplitude_linear,
      `MemoryProofs.CompressionDuhamel.projected_error]),
    (`MemoryProofs.CompressionReturn.disconnected_error, [`MemoryProofs.CSSComponentCompression.compressed_commute,
      `MemoryProofs.CSSComponentLeakage.selector_mul_disjoint]),
    (`MemoryProofs.CompressionReturn.disconnected_integral, [`MemoryProofs.CompressionReturn.disconnected_error,
      `MemoryProofs.CompressionDuhamel.projected_error]),
    (`MemoryProofs.CompressionReturn.disconnected_integral_squared, [`MemoryProofs.CompressionReturn.disconnected_error,
      `MemoryProofs.CompressionDuhamel.projected_error_squared]),
    (`MemoryProofs.CompressionReference.vector_projected_error, [`MemoryProofs.CompressionReference.column_norm,
      `MemoryProofs.CompressionDuhamel.projected_error]),
    (`MemoryProofs.CompressionReference.vector_projected_error_squared, [`MemoryProofs.CompressionReference.column_norm,
      `MemoryProofs.CompressionDuhamel.projected_error_squared]),
    (`MemoryProofs.CompressionReference.reference_projected_error, [`MemoryProofs.CompressionReference.lift_norm_le,
      `MemoryProofs.CompressionReference.vector_projected_error,
      `MemoryProofs.CompressionReference.lift_mul]),
    (`MemoryProofs.CompressionReference.reference_projected_error_squared, [`MemoryProofs.CompressionReference.lift_norm_le,
      `MemoryProofs.CompressionReference.vector_projected_error_squared,
      `MemoryProofs.CompressionReference.lift_mul]),
    (`MemoryProofs.GJContinuousReturn.physical_return, [`MemoryProofs.GJComponentOperators.physical_patch_steps,
      `MemoryProofs.CompressionReturn.disconnected_integral,
      `MemoryProofs.CompressionReturn.disconnected_integral_squared,
      `MemoryProofs.GJContinuousReturn.physical_adjoint]),
    (`MemoryProofs.GJContinuousReturn.tensor_return, [`MemoryProofs.GJComponentOperators.finite_tensor_steps,
      `MemoryProofs.CompressionReturn.disconnected_integral_squared])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.CompressionReturn.band_return
/- Verify that the GJ band-return interface packages both actual-orbit bounds. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.CompressionReturn.band_return, [`MemoryProofs.CompressionReturn.disconnected_integral,
      `MemoryProofs.CompressionReturn.disconnected_integral_squared])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.BoundaryDuhamel.interaction_boundary
#print axioms MemoryProofs.BoundaryDuhamel.boundary_error
#print axioms MemoryProofs.BoundaryDuhamel.boundary_growth
#print axioms MemoryProofs.PacketBoundary.incoming_block
#print axioms MemoryProofs.PacketBoundary.incoming_required
#print axioms MemoryProofs.PacketBoundary.incoming_high
#print axioms MemoryProofs.PacketBoundary.target_from_component
#print axioms MemoryProofs.BoundarySchedule.exposure_cauchy
#print axioms MemoryProofs.BoundarySchedule.step_growth
#print axioms MemoryProofs.BoundarySchedule.endpoint_growth
#print axioms MemoryProofs.BoundarySchedule.schedule_bound
#print axioms MemoryProofs.BoundaryCuts.cut_growth
#print axioms MemoryProofs.BoundaryCuts.cut_intertwines
#print axioms MemoryProofs.BoundaryCuts.schedule_with_cuts
#print axioms MemoryProofs.BoundaryCuts.preserving_cut_zero
#print axioms MemoryProofs.BoundaryReference.boundary_lift
#print axioms MemoryProofs.BoundaryReference.coupling_lift_le
#print axioms MemoryProofs.BoundaryReference.spectator_schedule
#print axioms MemoryProofs.BoundarySchedule.component_schedule
#print axioms MemoryProofs.GJBoundarySchedule.physical_schedule
#print axioms MemoryProofs.GJBoundarySchedule.tensor_schedule
#print axioms MemoryProofs.BoundarySchedule.entrance_zero
#print axioms MemoryProofs.BoundarySchedule.entrance_succ
#print axioms MemoryProofs.BoundaryReference.incoming_lift
#print axioms MemoryProofs.BoundaryCuts.diagonal_commutes
/- Verify that the piecewise hold estimates use the actual boundary and full trajectory. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.BoundaryDuhamel.interaction_boundary, [`MemoryProofs.CompressionDuhamel.interaction_identity,
      `MemoryProofs.CompressionDuhamel.complement_idempotent]),
    (`MemoryProofs.BoundaryDuhamel.boundary_error, [`MemoryProofs.BoundaryDuhamel.interaction_boundary,
      `MemoryProofs.SwapTransport.hold]),
    (`MemoryProofs.BoundaryDuhamel.boundary_growth, [`MemoryProofs.BoundaryDuhamel.boundary_error,
      `MemoryProofs.SwapTransport.hold]),
    (`MemoryProofs.PacketBoundary.incoming_block, [`MemoryProofs.CSSComponentCompression.selector_compl,
      `MemoryProofs.CSSComponentCompression.select_entry]),
    (`MemoryProofs.PacketBoundary.incoming_required, [`MemoryProofs.PacketBoundary.incoming_block]),
    (`MemoryProofs.PacketBoundary.incoming_high, [`MemoryProofs.CSSComponentCompression.disconnected_entry]),
    (`MemoryProofs.PacketBoundary.target_from_component, [`MemoryProofs.CSSComponentCompression.disconnected_entry,
      `MemoryProofs.CSSComponentCompression.select_entry]),
    (`MemoryProofs.BoundarySchedule.exposure_cauchy, [`MemoryProofs.CompressionDuhamel.integral_square_bound,
      `Finset.sum_mul_sq_le_sq_mul_sq]),
    (`MemoryProofs.BoundarySchedule.step_growth, [`MemoryProofs.PacketBoundary.incoming_block,
      `MemoryProofs.BoundaryDuhamel.boundary_growth,
      `MemoryProofs.BoundarySchedule.entrance]),
    (`MemoryProofs.BoundarySchedule.endpoint_growth, [`MemoryProofs.BoundarySchedule.step_growth]),
    (`MemoryProofs.BoundarySchedule.schedule_bound, [`MemoryProofs.BoundarySchedule.endpoint_growth,
      `MemoryProofs.BoundarySchedule.exposure_cauchy]),
    (`MemoryProofs.BoundaryCuts.cut_growth, [`MemoryProofs.CompressionDuhamel.complement_idempotent]),
    (`MemoryProofs.BoundaryCuts.cut_intertwines, [`MemoryProofs.BoundaryCuts.cut_growth,
      `MemoryProofs.BoundaryCuts.intertwining_block]),
    (`MemoryProofs.BoundaryCuts.schedule_with_cuts, [`MemoryProofs.BoundaryCuts.cut_growth,
      `MemoryProofs.BoundaryDuhamel.boundary_growth,
      `MemoryProofs.BoundaryCuts.entranceWithCuts_succ]),
    (`MemoryProofs.BoundaryCuts.preserving_cut_zero, [`MemoryProofs.BoundaryCuts.intertwining_block]),
    (`MemoryProofs.BoundaryReference.boundary_lift, [`MemoryProofs.BoundaryReference.incoming_lift,
      `MemoryProofs.BoundaryReference.selector_lift]),
    (`MemoryProofs.BoundaryReference.coupling_lift_le, [`MemoryProofs.BoundaryReference.boundary_lift,
      `MemoryProofs.CompressionReference.lift_norm_le]),
    (`MemoryProofs.BoundaryReference.spectator_schedule, [`MemoryProofs.BoundarySchedule.schedule_bound,
      `MemoryProofs.BoundaryReference.coupling_lift_le]),
    (`MemoryProofs.BoundarySchedule.component_schedule, [`MemoryProofs.PacketBoundary.incoming_high,
      `MemoryProofs.PacketBoundary.target_from_component,
      `MemoryProofs.BoundarySchedule.schedule_bound]),
    (`MemoryProofs.GJBoundarySchedule.physical_schedule, [`MemoryProofs.GJComponentOperators.physical_patch_steps,
      `MemoryProofs.GJContinuousReturn.physical_adjoint,
      `MemoryProofs.BoundarySchedule.component_schedule]),
    (`MemoryProofs.GJBoundarySchedule.tensor_schedule, [`MemoryProofs.GJComponentOperators.finite_tensor_steps,
      `MemoryProofs.GJContinuousReturn.tensorGenerator,
      `MemoryProofs.BoundarySchedule.component_schedule])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.FrozenNorm.endpoint
#print axioms MemoryProofs.FrozenNorm.frozen_isometry
#print axioms MemoryProofs.FrozenNorm.frozen_cancel
#print axioms MemoryProofs.FrozenNorm.driven_endpoint
#print axioms MemoryProofs.SmoothBoundary.integral_cauchy
#print axioms MemoryProofs.SmoothBoundary.smooth_bound
#print axioms MemoryProofs.SmoothCSS.cover_block
#print axioms MemoryProofs.SmoothCSS.allowed_block
#print axioms MemoryProofs.SmoothCSS.allowed_high
#print axioms MemoryProofs.SmoothCSS.high_cover
#print axioms MemoryProofs.SmoothCSS.component_smooth
#print axioms MemoryProofs.GJSmoothBoundary.physical_smooth
#print axioms MemoryProofs.GJSmoothBoundary.tensor_smooth
#print axioms MemoryProofs.SmoothReference.lift_factor
#print axioms MemoryProofs.SmoothReference.lift_coupling
#print axioms MemoryProofs.SmoothReference.spectator_smooth
#print axioms MemoryProofs.SmoothSchedule.flow_column
#print axioms MemoryProofs.SmoothSchedule.constant_column
#print axioms MemoryProofs.SmoothSchedule.schedule_with_cuts
#print axioms MemoryProofs.SmoothSchedule.intertwining_jump_zero
#print axioms MemoryProofs.MovingBoundary.projection_derivative
#print axioms MemoryProofs.MovingBoundary.entering_equation
#print axioms MemoryProofs.MovingBoundary.moving_bound
#print axioms MemoryProofs.SmoothBoundary.split_entrance
#print axioms MemoryProofs.SmoothCSS.initial_target_zero
#print axioms MemoryProofs.MovingBoundary.rotation_skew
#print axioms MemoryProofs.MovingBoundary.rotation_plus_incoming
/- Verify that the smooth bounds use the frozen anchor and the full projected forcing. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.FrozenNorm.endpoint, [`image_le_of_liminf_slope_right_le_deriv_boundary,
      `HasDerivWithinAt.liminf_right_slope_norm_le]),
    (`MemoryProofs.FrozenNorm.frozen_isometry, [`MemoryProofs.SwapTransport.hold,
      `MemoryProofs.SwapTransport.Path.norm_back,
      `MemoryProofs.SwapTransport.Path.norm_u]),
    (`MemoryProofs.FrozenNorm.frozen_cancel, [`MemoryProofs.FrozenNorm.rectangularMul,
      `MemoryProofs.SwapTransport.hold,
      `ContinuousLinearMap.hasDerivWithinAt_of_bilinear]),
    (`MemoryProofs.FrozenNorm.driven_endpoint, [`MemoryProofs.FrozenNorm.endpoint,
      `MemoryProofs.FrozenNorm.frozen_isometry,
      `MemoryProofs.FrozenNorm.frozen_cancel]),
    (`MemoryProofs.SmoothBoundary.integral_cauchy, [`discrim_le_zero]),
    (`MemoryProofs.SmoothBoundary.smooth_bound, [`MemoryProofs.SmoothBoundary.split_entrance,
      `MemoryProofs.FrozenNorm.driven_endpoint,
      `MemoryProofs.SmoothBoundary.integral_cauchy]),
    (`MemoryProofs.SmoothCSS.cover_block, [`MemoryProofs.CSSComponentCompression.select_entry,
      `MemoryProofs.CSSComponentCompression.selector_compl]),
    (`MemoryProofs.SmoothCSS.allowed_block, [`MemoryProofs.SmoothCSS.cover_block]),
    (`MemoryProofs.SmoothCSS.allowed_high, [`MemoryProofs.PacketBoundary.incoming_high]),
    (`MemoryProofs.SmoothCSS.high_cover, [`MemoryProofs.SmoothCSS.cover_block,
      `MemoryProofs.PacketBoundary.incoming_high]),
    (`MemoryProofs.SmoothCSS.component_smooth, [`MemoryProofs.SmoothCSS.allowed_block,
      `MemoryProofs.SmoothCSS.allowed_high,
      `MemoryProofs.SmoothBoundary.smooth_bound]),
    (`MemoryProofs.GJSmoothBoundary.physical_smooth, [`MemoryProofs.GJComponentOperators.physical_patch_steps,
      `MemoryProofs.GJContinuousReturn.physical_adjoint,
      `MemoryProofs.SmoothCSS.component_smooth]),
    (`MemoryProofs.GJSmoothBoundary.tensor_smooth, [`MemoryProofs.GJComponentOperators.finite_tensor_steps,
      `MemoryProofs.GJContinuousReturn.tensorGenerator,
      `MemoryProofs.SmoothCSS.component_smooth]),
    (`MemoryProofs.SmoothReference.lift_factor, [`MemoryProofs.CompressionReference.lift_mul,
      `MemoryProofs.CompressionReference.lift_one,
      `MemoryProofs.CompressionReference.lift_sub]),
    (`MemoryProofs.SmoothReference.lift_coupling, [`MemoryProofs.CompressionReference.lift_norm_le,
      `MemoryProofs.CompressionReference.lift_mul]),
    (`MemoryProofs.SmoothReference.spectator_smooth, [`MemoryProofs.SmoothBoundary.smooth_bound,
      `MemoryProofs.SmoothReference.lift_factor,
      `MemoryProofs.SmoothReference.lift_coupling,
      `MemoryProofs.SmoothReference.lift_continuous]),
    (`MemoryProofs.SmoothSchedule.flow_column, [`MemoryProofs.SwapTransport.rightColumn,
      `MemoryProofs.PacketHamiltonianVolterra.Flow.equation]),
    (`MemoryProofs.SmoothSchedule.constant_column, [`MemoryProofs.SwapTransport.rightColumn,
      `MemoryProofs.SwapTransport.hold]),
    (`MemoryProofs.SmoothSchedule.schedule_with_cuts, [`MemoryProofs.SmoothBoundary.smooth_bound,
      `MemoryProofs.BoundaryCuts.cut_growth]),
    (`MemoryProofs.SmoothSchedule.intertwining_jump_zero, [`MemoryProofs.BoundaryCuts.intertwining_block]),
    (`MemoryProofs.MovingBoundary.projection_derivative, [`MemoryProofs.ContourIntegrals.adjoint]),
    (`MemoryProofs.MovingBoundary.entering_equation, [`MemoryProofs.MovingBoundary.rotation_plus_incoming]),
    (`MemoryProofs.MovingBoundary.moving_bound, [`MemoryProofs.MovingBoundary.projection_derivative,
      `MemoryProofs.MovingBoundary.rotation_skew,
      `MemoryProofs.MovingBoundary.entering_equation,
      `MemoryProofs.FrozenNorm.driven_endpoint,
      `MemoryProofs.SmoothBoundary.integral_cauchy])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.BoundaryExposure.weighted_square
#print axioms MemoryProofs.BoundaryExposure.square_integral_le_set
#print axioms MemoryProofs.BoundaryExposure.weighted_set_budget
#print axioms MemoryProofs.BoundaryExposure.protected_endpoint
#print axioms MemoryProofs.MovingExposure.moving_window
#print axioms MemoryProofs.MovingExposure.fixed_window
#print axioms MemoryProofs.MovingExposure.moving_ray
#print axioms MemoryProofs.EnergyExposure.tilted_amplitude
#print axioms MemoryProofs.EnergyExposure.tilted_occupation
#print axioms MemoryProofs.EnergyExposure.moment_window
#print axioms MemoryProofs.EnergyExposure.component_moment_window
#print axioms MemoryProofs.EnergyExposure.component_start_squared
#print axioms MemoryProofs.GJExposure.tensor_moment_window
/- Verify that the the uniform-in-time estimates use the actual trajectory, the weighted integral budget, and the real row-locality proof. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.BoundaryExposure.weighted_square, [`MemoryProofs.SmoothBoundary.integral_cauchy]),
    (`MemoryProofs.BoundaryExposure.square_integral_le_set, [`MeasureTheory.setIntegral_mono_set]),
    (`MemoryProofs.BoundaryExposure.weighted_set_budget, [`MemoryProofs.BoundaryExposure.weighted_square,
      `MemoryProofs.BoundaryExposure.square_integral_le_set]),
    (`MemoryProofs.BoundaryExposure.protected_endpoint, [`Real.le_sqrt_of_sq_le]),
    (`MemoryProofs.MovingExposure.moving_window, [`MemoryProofs.MovingBoundary.moving_bound,
      `MemoryProofs.BoundaryExposure.weighted_set_budget,
      `MemoryProofs.BoundaryExposure.protected_endpoint]),
    (`MemoryProofs.MovingExposure.fixed_window, [`MemoryProofs.SmoothBoundary.smooth_bound,
      `MemoryProofs.BoundaryExposure.weighted_set_budget,
      `MemoryProofs.BoundaryExposure.protected_endpoint]),
    (`MemoryProofs.MovingExposure.moving_ray, [`MemoryProofs.MovingExposure.moving_window]),
    (`MemoryProofs.EnergyExposure.tilted_amplitude, [`MemoryProofs.CSSComponentCompression.selector,
      `Matrix.l2_opNorm_mul]),
    (`MemoryProofs.EnergyExposure.tilted_occupation, [`MemoryProofs.EnergyExposure.tilted_amplitude]),
    (`MemoryProofs.EnergyExposure.moment_window, [`MemoryProofs.EnergyExposure.tilted_occupation,
      `MemoryProofs.MovingExposure.fixed_window]),
    (`MemoryProofs.EnergyExposure.component_moment_window, [`MemoryProofs.EnergyExposure.moment_window,
      `MemoryProofs.SmoothCSS.allowed_high,
      `MemoryProofs.SmoothCSS.allowed_block]),
    (`MemoryProofs.EnergyExposure.component_start_squared, [`MemoryProofs.SmoothCSS.initial_target_zero]),
    (`MemoryProofs.GJExposure.tensor_moment_window, [`MemoryProofs.EnergyExposure.component_moment_window,
      `MemoryProofs.GJComponentOperators.finite_tensor_steps,
      `MemoryProofs.GJContinuousReturn.tensorGenerator])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."

#print axioms MemoryProofs.CSSBoundaryTilt.read_penalty
#print axioms MemoryProofs.CSSBoundaryTilt.chip_penalty_local
#print axioms MemoryProofs.CSSBoundaryTilt.energy_eq
#print axioms MemoryProofs.CSSBoundaryTilt.patch_local
#print axioms MemoryProofs.PacketTiltExposure.rectangular_moment
#print axioms MemoryProofs.PacketTiltExposure.envelope_growth
#print axioms MemoryProofs.PacketTiltExposure.defect_window
#print axioms MemoryProofs.PacketExactExposure.exact_schedule_window
#print axioms MemoryProofs.PacketExactExposure.diagonal_defect
#print axioms MemoryProofs.PacketExactExposure.stage_defect
#print axioms MemoryProofs.PacketExactExposure.stage_coupling
#print axioms MemoryProofs.GJScheduledTilt.incident_degree
#print axioms MemoryProofs.GJScheduledTilt.patch_energy_local
#print axioms MemoryProofs.GJScheduledTilt.tensor_patch_local
#print axioms MemoryProofs.GJScheduledTilt.tensor_stage_defect
#print axioms MemoryProofs.GJScheduledTilt.tensor_schedule_window
#print axioms MemoryProofs.PacketTiltExposure.tilt_clean
#print axioms MemoryProofs.PacketExactExposure.active_layer
#print axioms MemoryProofs.ContourSpinCost.Local.tensor
/- Verify that the the exact schedule estimates use the physical row incidence and packet tilt transport. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let tests := [
    (`MemoryProofs.CSSBoundaryTilt.read_penalty, [`MemoryProofs.PacketCheckReadout.projector_action]),
    (`MemoryProofs.CSSBoundaryTilt.chip_penalty_local, [`MemoryProofs.CSSBoundaryTilt.read_penalty,
      `MemoryProofs.CSSPauliChecks.check_local]),
    (`MemoryProofs.CSSBoundaryTilt.energy_eq, [`MemoryProofs.LogisticLocal.penalty_sum]),
    (`MemoryProofs.CSSBoundaryTilt.patch_local, [`MemoryProofs.PacketEnergyClosure.basis_local,
      `MemoryProofs.CSSBoundaryTilt.chip_penalty_local,
      `MemoryProofs.CSSBoundaryTilt.energy_eq]),
    (`MemoryProofs.PacketTiltExposure.rectangular_moment, [`MemoryProofs.PacketTilt.propagator,
      `MemoryProofs.PacketTiltExposure.reciprocal,
      `MemoryProofs.PacketTiltExposure.tilted_generator_defect]),
    (`MemoryProofs.PacketTiltExposure.envelope_growth, [`MemoryProofs.SmoothBoundary.split_entrance,
      `MemoryProofs.FrozenNorm.driven_endpoint]),
    (`MemoryProofs.PacketTiltExposure.defect_window, [`MemoryProofs.PacketTiltExposure.rectangular_moment,
      `MemoryProofs.EnergyExposure.tilted_amplitude,
      `MemoryProofs.PacketTiltExposure.envelope_growth,
      `MemoryProofs.SmoothSchedule.flow_column]),
    (`MemoryProofs.PacketExactExposure.exact_schedule_window, [`MemoryProofs.PacketTiltExposure.defect_window,
      `MemoryProofs.PacketExactExposure.active_layer,
      `MemoryProofs.PacketHamiltonianVolterra.scheduleFlow,
      `MemoryProofs.PacketHamiltonianVolterra.propagate_start]),
    (`MemoryProofs.PacketExactExposure.diagonal_defect, [`MemoryProofs.PacketTiltExposure.reciprocal]),
    (`MemoryProofs.PacketExactExposure.stage_defect, [`MemoryProofs.PacketTilt.local_defect,
      `MemoryProofs.PacketExactExposure.diagonal_defect]),
    (`MemoryProofs.PacketExactExposure.stage_coupling, [`MemoryProofs.CSSComponentCompression.select_entry,
      `MemoryProofs.CSSComponentLeakage.selector_norm]),
    (`MemoryProofs.GJScheduledTilt.incident_degree, [`MemoryProofs.GJCharacterFamily.X_support,
      `MemoryProofs.GJCharacterFamily.Z_support,
      `MemoryProofs.CSSBoundaryTilt.row_patch_mem]),
    (`MemoryProofs.GJScheduledTilt.patch_energy_local, [`MemoryProofs.GJScheduledTilt.incident_degree,
      `MemoryProofs.CSSBoundaryTilt.patch_local]),
    (`MemoryProofs.GJScheduledTilt.tensor_patch_local, [`MemoryProofs.GJScheduledTilt.patch_energy_local,
      `MemoryProofs.ContourSpinCost.Local.tensor]),
    (`MemoryProofs.GJScheduledTilt.tensor_stage_defect, [`MemoryProofs.GJScheduledTilt.tensor_patch_local,
      `MemoryProofs.PacketExactExposure.stage_defect]),
    (`MemoryProofs.GJScheduledTilt.tensor_schedule_window, [`MemoryProofs.PacketExactExposure.exact_schedule_window,
      `MemoryProofs.PacketExactExposure.stage_coupling,
      `MemoryProofs.GJScheduledTilt.tensor_stage_defect,
      `MemoryProofs.GJComponentOperators.finite_tensor_steps,
      `MemoryProofs.SmoothCSS.high_cover])]
  for (root, required) in tests do
    let (_, deps) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing proof dependency {root} → {n}"
    logInfo m!"{root} verified {required.length} proof dependencies, axioms {deps.axioms}."
