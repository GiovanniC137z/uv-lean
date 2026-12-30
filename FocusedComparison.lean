import UV

/-! Selected checked entry points for docs/named-review.md.
Run `lake env lean FocusedComparison.lean` to inspect the theorem types.
The full transitive axiom audit is in UVAudit.lean. -/

-- 1. Horizontal magnetic heat trace (prop:horizontal-magnetic-word-uv)
#check UV.HorizontalField.physical_quadratic
#check UV.HorizontalField.state_logarithm
#check UV.HorizontalField.physical_trace
#check UV.HorizontalField.physical_coefficients

-- 2. Susceptibility above the spin-kernel threshold (thm:softward-real-charge-uv)
#check UV.SlabPhoton.Harmonics.fixed_real_charge
#check UV.SlabPhoton.Harmonics.first_mode
#check UV.HeatBulk.Score.finite_identities

-- 3. Susceptibility at every positive mass (thm:softward-allmass-uv)
#check UV.SlabPhoton.Periodic.exact_second_difference
#check UV.SlabPhoton.Harmonics.all_positive_mass
#check UV.HeatBulk.Score.classical
#check UV.HeatBulk.Score.full_identities

-- 4. Real Wilson determinant at fluctuating depth (thm:dualrev-uvheat-real)
#check UV.CriticalWilson.Chords.real_charge
#check UV.CriticalWilson.Chords.absolute_patterns
#check UV.CriticalWilson.Chords.fixed_mixed

-- 5. Charge derivatives at exact matching (prop:uvheat-critical-charge)
#check UV.CriticalWilson.Chords.matched_critical_charge
#check UV.CriticalWilson.Chords.mixed_quotient
#check UV.CriticalWilson.Chords.fixed_coefficients

-- 6. Weak-charge expansion at the origin (cor:uv-geom-charge-origin)
#check UV.CriticalWilson.Chords.weak_charge_origin
#check UV.CriticalWilson.Chords.charge_jet
#check UV.CriticalWilson.Chords.quotient_three

-- 7. Bulk magnetic obstruction (thm:bulk-magnetic-uv)
#check UV.HeatBulk.Volume.Magnetic.bulk_magnetic_uv
#check UV.HeatBulk.Volume.Magnetic.bulk_reflection_obstruction_uv
#check UV.HeatBulk.Score.mixed_covariance
#check UV.HeatBulk.Score.charge_sensitive

-- 8. Mobile charged transfer (prop:sp-uv-mobile-transfer)
#check UV.SliceFrame.mobile_pair
#check UV.PauliFierz.Charge.mobile_transfer
#check UV.SliceFrame.borel_pair
#check UV.SliceFrame.keeps_pair

-- 9. Unit limiting speed at fluctuating depth (prop:closure-uv-radial-light)
#check UV.RadialLight.unit_speed_radial_light
#check UV.RadialLight.Mode.unit_speed
#check UV.RadialLight.Mode.two_atoms

-- 10. Neutral ground state and charged endpoints (prop:cl-gauss-charge-uv)
#check UV.WilsonForm.Lowest.charged_transfer
#check UV.WilsonForm.Lowest.strict_drop
#check UV.WilsonForm.Lowest.endpoints
#check UV.WilsonForm.Decay.Localization.charged_localization

-- 11. Ordered charged transfer on the slab (prop:physical-moving-ordered-uv)
#check UV.OpticalMoment.Model.physical_moving_ordered
#check UV.OpticalMoment.Model.time_connected
#check UV.OpticalMoment.Model.full_absolute

-- 12. Carrier-frequency traces of moving lines (prop:seam-moving-frequencies-uv)
#check UV.OpticalMoment.Model.seam_moving_frequencies
#check UV.OpticalMoment.Model.graph_rule
#check UV.OpticalMoment.Model.finite_subtraction

-- 13. Arbitrary finite scalar or derivative hopping (thm:seam-moving-allg-uv)
#check UV.OpticalMoment.Model.physical_moving_allg
#check UV.OpticalMoment.Model.arbitrary_complete
#check UV.OpticalMoment.MovingVacuum.reference_bound

-- 14. Uniformity over conserved angular sectors (cor:seam-moving-bfv-uv)
#check UV.OpticalMoment.Model.uniform_graph
#check UV.OpticalMoment.Model.seam_moving_bfv
#check UV.WilsonForm.AngularVacuum.moving_bfv

-- 15. Closed scalar returns with angular shifts (prop:seam-moving-shifts-uv)
#check UV.OpticalMoment.Model.seam_moving_shifts
#check UV.OpticalMoment.Model.orbit_connected
#check UV.WilsonForm.AngularVacuum.moving_orbit

-- 16. The switched two-pair obstruction (prop:seam-uv-two-pair)
#check UV.BandExchange.seam_uv_two_pair
#check UV.BandExchange.signed_vacuum
#check UV.BandExchange.signed_response
#check UV.BandExchange.logarithmic

-- 17. Neutral scalar optical hopping (prop:optical-neutral-uv)
#check UV.OpticalMoment.Model.optical_neutral
#check UV.OpticalMoment.Model.physical_positive
#check UV.OpticalMoment.Model.neutral_absolute

-- 18. Optical Hamiltonian and ordered graphs (thm:optical-moving-dressed-uv)
#check UV.WilsonForm.Band.dressed_all
#check UV.OpticalMoment.Model.dressed_optical
#check UV.WilsonForm.AngularVacuum.fixed_realized

-- 19. Uniform joint bound for conserved angular labels (thm:seam-calibrated-joint-uv)
#check UV.OpticalMoment.Model.seam_calibrated_joint
#check UV.OpticalMoment.Model.graph_rule
#check UV.OpticalMoment.Model.connected_recursion

-- 20. Calibrated angular transitions through zero (cor:seam-optical-shifts-uv)
#check UV.OpticalMoment.Model.seam_optical_shifts
#check UV.WilsonForm.AngularVacuum.optical_shifts
#check UV.OpticalMoment.Model.vacuum_positive

-- 21. Two constitutive boundary sources (prop:constitutive-source-uv)
#check UV.OpticalMoment.Model.displacement_spin
#check UV.OpticalMoment.Model.constitutive_source
#check UV.OpticalMoment.Model.source_graph
#check UV.SectorPlane.Plane.constitutive_vectorial_pole

-- 22. Transport of the retained chiral block (prop:omega-chiral-uv)
#check UV.omega_weyl_charge_identification
#check UV.OpticalMoment.Model.physical_coefficient_identity
#check UV.OpticalMoment.Model.physical_conserving
#check UV.OpticalMoment.Model.physical_shifting

-- 23. Bare coefficients on the Abelian quotient (thm:omega-quotient-uv)
#check UV.OpticalMoment.Model.omega_quotient
#check UV.MovingGauss.physical_gauss_hamiltonian_reduction
#check UV.OpticalMoment.Model.Contraction.dressed_value

-- 24. Dynamical flat connection (cor:constitutive-holonomy-uv)
#check UV.OpticalMoment.Model.constitutive_holonomy
#check UV.OpticalMoment.Rotor.neutral_projection
#check UV.OpticalMoment.Model.rotor_positive

-- 25. Magnetic line bundles (prop:constitutive-magnetic-uv)
#check UV.OpticalMoment.Model.constitutive_magnetic_uv
#check UV.OpticalMoment.Model.magnetic_sectors
#check UV.OpticalMoment.Model.sector_strict
#check UV.OpticalMoment.Model.sector_ratio

-- 26. Massive singlet and mixed contacts (thm:omega-singlet-uv)
#check UV.OpticalMoment.Model.omega_singlet
#check UV.OpticalMoment.Model.optical_quartic
#check UV.OpticalMoment.Model.optical_contact

-- 27. Independent transverse bulk photons (cor:constitutive-bulk-uv)
#check UV.OpticalMoment.Model.constitutive_bulk
#check UV.OpticalMoment.Model.paired_physical
#check UV.OpticalMoment.Model.Measured.bulk_graph

-- 28. Continuous spatial graph densities (prop:omega-continuum-uv)
#check UV.OpticalMoment.Model.omega_continuum
#check UV.OpticalMoment.Model.continuous_normal_graph
#check UV.OpticalMoment.ContinuousLoop.Plan.graph_joint

-- 29. Massive flights at finite joint order (prop:carrier-flight-uv)
#check UV.OpticalMoment.Model.carrier_flight_uv
#check UV.OpticalMoment.Model.moving_depth_flights
#check UV.OpticalMoment.Model.raised_transport

-- 30. Dressed flights and the real-charge diagonal (thm:carrier-flight-dressed-uv)
#check UV.WilsonForm.FlightVacuum.carrier_flight_real_and_orders
#check UV.OpticalMoment.Model.carrier_flight_dressed_uv
#check UV.WilsonForm.FlightVacuum.vacuum_positive
#check UV.WilsonForm.AngularVacuum.flight_independent

-- 31. Independent mass visits and neutral thresholds (prop:carrier-mass-visits-uv)
#check UV.OpticalMoment.Model.Tower.Visits.carrier_mass_visits_uv
#check UV.OpticalMoment.Model.Tower.Visits.all_modes
#check UV.OpticalMoment.Model.Tower.Hop.bulk_log
#check UV.OpticalMoment.Model.Tower.Hop.neutral_response

-- 32. The fixed-width Dirac action (prop:repair-dirac-uv)
#check UV.FixedShell.fixed_width
#check UV.FixedShell.graph_bound
#check UV.FixedShell.Coeff.quotient_value
#check UV.repair_hamiltonian_shell

-- 33. Local normal measurements and spatial volume (prop:replacement-local-normal-uv)
#check UV.LocalNormal.replacement_local_normal_uv
#check UV.LocalNormal.Network.joint_extensive
#check UV.LocalNormal.Network.rooted

-- 34. The conversion Hamiltonian and the forward cone (prop:replacement-conversion-cone-uv)
#check UV.Conversion.Model.replacement_conversion_cone_uv
#check UV.Conversion.Interaction.joint_cone
#check UV.Conversion.Model.positive_current
#check UV.SliceFrame.magnetic_sum

-- 35. Complete rooted heat vertices and the perturbative pole (prop:ward-normal-graphs-uv)
#check UV.PairPlane.Diagonal.maxwell_graphs
#check UV.PairPlane.Diagonal.mixed_graphs
#check UV.PairPlane.Diagonal.photon_pole

-- 36. The inclusive optical obstruction (prop:parity-optical-log-uv)
#check UV.ParityFinish.determinant_obstruction
#check UV.ParityFinish.physical_jump
#check UV.ParityFinish.optical_of_physical

-- 37. Euclidean coefficients in the spatial box limit (cor:seam-uv-open-boxlimit)
#check UV.BoxLimit.Source.source_fixed
#check UV.BoxLimit.Source.source_two_point
#check UV.BoxLimit.Source.source_packets

-- 38. Unexpanded neutral slab covariance (thm:closing-uv-positive-susceptibility)
#check UV.SlabPhoton.Vacuum.neutral_susceptibility
#check UV.SlabPhoton.Vacuum.physical_form
#check UV.SlabPhoton.Vacuum.limiting_form

-- 39. Stationary neutral limits and magnetic positivity (cor:closing-uv-pair-bulk)
#check UV.PhotonLimit.Cell.closing_uv_pair_bulk
#check UV.PhotonLimit.Cell.pair_bulk_at
#check UV.PhotonLimit.Cell.Family.Process.magnetic_positive

/- Additional proof steps in the same statements. -/

-- Step 3. Resolvent and winding on the cover
#check UV.SlabPhoton.Cover.winding
#check UV.SlabPhoton.Cover.magnetic

-- Step 4. Probe contacts on the original Wilson source
#check UV.SlabPhoton.Contact.contacts
#check UV.SlabPhoton.Contact.Book.mixed_along

-- Step 5. Logarithmic deficit and its derivatives
#check UV.CriticalWilson.LogDeficit.physical_spectrum
#check UV.CriticalWilson.LogDeficit.Skew.size
#check UV.CriticalWilson.LogDeficit.real_charge

-- Step 5–6. Uniform estimate on the charge window
#check UV.CriticalWilson.Exponential.supremum
#check UV.CriticalWilson.Exponential.quartic_chart

-- Step 4–6. Limits over the original finite mode sets
#check UV.CriticalWilson.Chords.finite_price
#check UV.CriticalWilson.Chords.radialCost_int
#check UV.CriticalWilson.Chords.sample_L1
#check UV.CriticalWilson.Chords.finiteFree_positive
#check UV.CriticalWilson.Chords.simultaneous_quotient
#check UV.CriticalWilson.Chords.finite_mixed
#check UV.CriticalWilson.Chords.mixed_origin

-- Step 12. Interval maximum and decay in both frequencies
#check UV.MovingChargedDepth.Maximal.weighted_intervals
#check UV.MovingChargedDepth.Maximal.interval_maximal_slab
#check UV.MovingChargedDepth.Maximal.fourier_intervals
#check UV.MovingChargedDepth.Maximal.moving_mark_slab
#check UV.MovingChargedDepth.Maximal.inverse_supremum_slab

-- Step 35. Heat coefficient from the coupled square
#check UV.PairPlane.Rooted.root_coefficient
#check UV.PairPlane.Rooted.paired_root_bound
#check UV.PairPlane.Rooted.joint_integrable

-- Step 33. From the physical Fourier kernel to a Gaussian field
#check UV.LocalNormal.Spectrum.radial_normalization
#check UV.LocalNormal.Spectrum.mass_shell
#check UV.LocalNormal.Spectrum.reflected_psd
#check UV.LocalNormal.Spectrum.kernel
#check UV.LocalNormal.Spectrum.covariance_norm
#check UV.LocalNormal.Spectrum.covariance_trace
#check UV.LocalNormal.Spectrum.diagonal
#check UV.LocalNormal.Spectrum.Wave.log_moment
#check UV.LocalNormal.Spectrum.Process.uniform_cost
#check UV.LocalNormal.Spectrum.Process.coefficient_eq
#check UV.LocalNormal.Spectrum.Process.connected_order

-- Step 33–34. One space-time process for all normal measurements
#check UV.LocalNormal.Spectrum.Process.finite_law
#check UV.LocalNormal.Spectrum.Process.marginal
#check UV.LocalNormal.Spectrum.common_process

-- Step 34. Conversion contacts on the common process
#check UV.LocalNormal.Spectrum.Process.conversion_block
#check UV.LocalNormal.Spectrum.Process.conversion_order

-- Step 35. Vary the incident direction and both probes
#check UV.PairPlane.Diagonal.Screen.unit_polarizations
#check UV.PairPlane.Diagonal.Screen.projector
#check UV.PairPlane.Diagonal.Screen.matrix_joint
#check UV.PairPlane.Diagonal.Screen.resolvent_slice
#check UV.PairPlane.Diagonal.Screen.Axes.lift_left
#check UV.PairPlane.Diagonal.Screen.Axes.lift_right
#check UV.PairPlane.Diagonal.Screen.uniform_photon_pole
#check UV.PairPlane.Diagonal.Screen.Axes.same_residue

-- Step 37. Polarized data and the same reciprocal grid
#check UV.BoxLimit.Uniform.local_chart
#check UV.BoxLimit.Uniform.source_local
#check UV.BoxLimit.Uniform.full_routing
#check UV.BoxLimit.Uniform.single_grid

-- Step 37. External packets meeting a singular polarization axis
#check UV.BoxLimit.Uniform.weight_ae
#check UV.BoxLimit.Uniform.polarized_packets
#check UV.BoxLimit.Uniform.choice_independent

-- Step 1. Free Cartesian momenta, translated Landau modes and the uniform error
#check UV.HorizontalField.Cartesian.pushforward
#check UV.HorizontalField.Cartesian.free_readout
#check UV.HorizontalField.Cartesian.field_readout
#check UV.HorizontalField.Cartesian.joint_factor
#check UV.HorizontalField.Cartesian.diagonal_integral
#check UV.HorizontalField.Cartesian.root_quadratic
#check UV.HorizontalField.Cartesian.all_fields
#check UV.HorizontalField.Cartesian.preparations
#check UV.HorizontalField.Cartesian.unweighted
#check UV.HorizontalField.Cartesian.joint_limit
#check UV.HorizontalField.Cartesian.fixed_divergence

-- Step 39. Weight on the scale of the spatial momentum
#check UV.PhotonBand.Window.point
#check UV.PhotonBand.Window.integrated
#check UV.PhotonBand.Window.central
#check UV.PhotonBand.Window.gapless
#check UV.PhotonBand.Window.original_mass
#check UV.PhotonBand.Window.mode_weight
#check UV.PhotonBand.Window.scaled

-- Step 39. Consequences in the same stationary limit
#check UV.PhotonLimit.Cell.Family.Average.soft_modes
#check UV.PhotonLimit.Cell.Family.Average.low_region
#check UV.PhotonLimit.Cell.Family.Average.no_gap
#check UV.PhotonLimit.Cell.Family.Average.uniform_directions
#check UV.PhotonLimit.Cell.Family.Average.no_rate
#check UV.PhotonLimit.Cell.Family.Average.stationary

-- Step 20. From positive trace-class states to complex graph densities
#check UV.OpticalMoment.StateTrace.columns
#check UV.OpticalMoment.StateTrace.reconstruct
#check UV.OpticalMoment.StateTrace.preparation_iff
#check UV.OpticalMoment.StateTrace.least_cost
#check UV.OpticalMoment.StateTrace.same_read
#check UV.OpticalMoment.StateTrace.Ends.independent
#check UV.OpticalMoment.StateTrace.Ends.same_kernel
#check UV.OpticalMoment.StateTrace.Ends.common
#check UV.OpticalMoment.StateTrace.common_graph
#check UV.OpticalMoment.StateTrace.all_states

-- Step 20. Sharp state cost and finite preparations at fixed electric order
#check UV.OpticalMoment.StateTrace.Ends.observe
#check UV.OpticalMoment.StateTrace.Ends.stability
#check UV.OpticalMoment.StateTrace.graph_stability
#check UV.OpticalMoment.StateTrace.connected_limit
#check UV.OpticalMoment.StateTrace.exact_tail
#check UV.OpticalMoment.StateTrace.lost_zero
#check UV.OpticalMoment.StateTrace.finite_graph_error
#check UV.OpticalMoment.StateTrace.finite_connected

-- Step 21–25. Optical sources, the physical quotient and finite magnetic sectors
#check UV.OpticalMoment.StateTrace.both_sources
#check UV.OpticalMoment.StateTrace.chiral_eq
#check UV.OpticalMoment.StateTrace.quotient_density
#check UV.OpticalMoment.StateTrace.rotor_shared
#check UV.OpticalMoment.StateTrace.rotor_connected_eq
#check UV.OpticalMoment.StateTrace.neutral_shared
#check UV.OpticalMoment.StateTrace.magnetic_connected

-- Step 26–28. Mixed degrees and bulk and continuous graphs
#check UV.OpticalMoment.StateTrace.mixed_connected_eq
#check UV.OpticalMoment.StateTrace.bulk_shared
#check UV.OpticalMoment.StateTrace.bulk_connected_eq
#check UV.OpticalMoment.StateTrace.spatial_shared

-- Step 30. One dispersive graph expression evaluated on two preparations
#check UV.OpticalMoment.StateTrace.sea_shared
#check UV.OpticalMoment.StateTrace.flight_shared
#check UV.OpticalMoment.StateTrace.recover
#check UV.OpticalMoment.StateTrace.evaluated
#check UV.OpticalMoment.StateTrace.sea_connected_eq
#check UV.OpticalMoment.StateTrace.dressed_same

-- Every linked entry point must be a theorem in the compiled environment.
run_cmd do
  let env ← Lean.getEnv
  let names : Array Lean.Name := #[
    `UV.BandExchange.logarithmic,
    `UV.BandExchange.seam_uv_two_pair,
    `UV.BandExchange.signed_response,
    `UV.BandExchange.signed_vacuum,
    `UV.BoxLimit.Source.source_fixed,
    `UV.BoxLimit.Source.source_packets,
    `UV.BoxLimit.Source.source_two_point,
    `UV.BoxLimit.Uniform.choice_independent,
    `UV.BoxLimit.Uniform.full_routing,
    `UV.BoxLimit.Uniform.local_chart,
    `UV.BoxLimit.Uniform.polarized_packets,
    `UV.BoxLimit.Uniform.single_grid,
    `UV.BoxLimit.Uniform.source_local,
    `UV.BoxLimit.Uniform.weight_ae,
    `UV.Conversion.Interaction.joint_cone,
    `UV.Conversion.Model.positive_current,
    `UV.Conversion.Model.replacement_conversion_cone_uv,
    `UV.CriticalWilson.Chords.absolute_patterns,
    `UV.CriticalWilson.Chords.charge_jet,
    `UV.CriticalWilson.Chords.finiteFree_positive,
    `UV.CriticalWilson.Chords.finite_mixed,
    `UV.CriticalWilson.Chords.finite_price,
    `UV.CriticalWilson.Chords.fixed_coefficients,
    `UV.CriticalWilson.Chords.fixed_mixed,
    `UV.CriticalWilson.Chords.matched_critical_charge,
    `UV.CriticalWilson.Chords.mixed_origin,
    `UV.CriticalWilson.Chords.mixed_quotient,
    `UV.CriticalWilson.Chords.quotient_three,
    `UV.CriticalWilson.Chords.radialCost_int,
    `UV.CriticalWilson.Chords.real_charge,
    `UV.CriticalWilson.Chords.sample_L1,
    `UV.CriticalWilson.Chords.simultaneous_quotient,
    `UV.CriticalWilson.Chords.weak_charge_origin,
    `UV.CriticalWilson.Exponential.quartic_chart,
    `UV.CriticalWilson.Exponential.supremum,
    `UV.CriticalWilson.LogDeficit.Skew.size,
    `UV.CriticalWilson.LogDeficit.physical_spectrum,
    `UV.CriticalWilson.LogDeficit.real_charge,
    `UV.FixedShell.Coeff.quotient_value,
    `UV.FixedShell.fixed_width,
    `UV.FixedShell.graph_bound,
    `UV.HeatBulk.Score.charge_sensitive,
    `UV.HeatBulk.Score.classical,
    `UV.HeatBulk.Score.finite_identities,
    `UV.HeatBulk.Score.full_identities,
    `UV.HeatBulk.Score.mixed_covariance,
    `UV.HeatBulk.Volume.Magnetic.bulk_magnetic_uv,
    `UV.HeatBulk.Volume.Magnetic.bulk_reflection_obstruction_uv,
    `UV.HorizontalField.Cartesian.all_fields,
    `UV.HorizontalField.Cartesian.diagonal_integral,
    `UV.HorizontalField.Cartesian.field_readout,
    `UV.HorizontalField.Cartesian.fixed_divergence,
    `UV.HorizontalField.Cartesian.free_readout,
    `UV.HorizontalField.Cartesian.joint_factor,
    `UV.HorizontalField.Cartesian.joint_limit,
    `UV.HorizontalField.Cartesian.preparations,
    `UV.HorizontalField.Cartesian.pushforward,
    `UV.HorizontalField.Cartesian.root_quadratic,
    `UV.HorizontalField.Cartesian.unweighted,
    `UV.HorizontalField.physical_coefficients,
    `UV.HorizontalField.physical_quadratic,
    `UV.HorizontalField.physical_trace,
    `UV.HorizontalField.state_logarithm,
    `UV.LocalNormal.Network.joint_extensive,
    `UV.LocalNormal.Network.rooted,
    `UV.LocalNormal.Spectrum.Process.coefficient_eq,
    `UV.LocalNormal.Spectrum.Process.connected_order,
    `UV.LocalNormal.Spectrum.Process.conversion_block,
    `UV.LocalNormal.Spectrum.Process.conversion_order,
    `UV.LocalNormal.Spectrum.Process.finite_law,
    `UV.LocalNormal.Spectrum.Process.marginal,
    `UV.LocalNormal.Spectrum.Process.uniform_cost,
    `UV.LocalNormal.Spectrum.Wave.log_moment,
    `UV.LocalNormal.Spectrum.common_process,
    `UV.LocalNormal.Spectrum.covariance_norm,
    `UV.LocalNormal.Spectrum.covariance_trace,
    `UV.LocalNormal.Spectrum.diagonal,
    `UV.LocalNormal.Spectrum.kernel,
    `UV.LocalNormal.Spectrum.mass_shell,
    `UV.LocalNormal.Spectrum.radial_normalization,
    `UV.LocalNormal.Spectrum.reflected_psd,
    `UV.LocalNormal.replacement_local_normal_uv,
    `UV.MovingChargedDepth.Maximal.fourier_intervals,
    `UV.MovingChargedDepth.Maximal.interval_maximal_slab,
    `UV.MovingChargedDepth.Maximal.inverse_supremum_slab,
    `UV.MovingChargedDepth.Maximal.moving_mark_slab,
    `UV.MovingChargedDepth.Maximal.weighted_intervals,
    `UV.MovingGauss.physical_gauss_hamiltonian_reduction,
    `UV.OpticalMoment.ContinuousLoop.Plan.graph_joint,
    `UV.OpticalMoment.Model.Contraction.dressed_value,
    `UV.OpticalMoment.Model.Measured.bulk_graph,
    `UV.OpticalMoment.Model.Tower.Hop.bulk_log,
    `UV.OpticalMoment.Model.Tower.Hop.neutral_response,
    `UV.OpticalMoment.Model.Tower.Visits.all_modes,
    `UV.OpticalMoment.Model.Tower.Visits.carrier_mass_visits_uv,
    `UV.OpticalMoment.Model.arbitrary_complete,
    `UV.OpticalMoment.Model.carrier_flight_dressed_uv,
    `UV.OpticalMoment.Model.carrier_flight_uv,
    `UV.OpticalMoment.Model.connected_recursion,
    `UV.OpticalMoment.Model.constitutive_bulk,
    `UV.OpticalMoment.Model.constitutive_holonomy,
    `UV.OpticalMoment.Model.constitutive_magnetic_uv,
    `UV.OpticalMoment.Model.constitutive_source,
    `UV.OpticalMoment.Model.continuous_normal_graph,
    `UV.OpticalMoment.Model.displacement_spin,
    `UV.OpticalMoment.Model.dressed_optical,
    `UV.OpticalMoment.Model.finite_subtraction,
    `UV.OpticalMoment.Model.full_absolute,
    `UV.OpticalMoment.Model.graph_rule,
    `UV.OpticalMoment.Model.magnetic_sectors,
    `UV.OpticalMoment.Model.moving_depth_flights,
    `UV.OpticalMoment.Model.neutral_absolute,
    `UV.OpticalMoment.Model.omega_continuum,
    `UV.OpticalMoment.Model.omega_quotient,
    `UV.OpticalMoment.Model.omega_singlet,
    `UV.OpticalMoment.Model.optical_contact,
    `UV.OpticalMoment.Model.optical_neutral,
    `UV.OpticalMoment.Model.optical_quartic,
    `UV.OpticalMoment.Model.orbit_connected,
    `UV.OpticalMoment.Model.paired_physical,
    `UV.OpticalMoment.Model.physical_coefficient_identity,
    `UV.OpticalMoment.Model.physical_conserving,
    `UV.OpticalMoment.Model.physical_moving_allg,
    `UV.OpticalMoment.Model.physical_moving_ordered,
    `UV.OpticalMoment.Model.physical_positive,
    `UV.OpticalMoment.Model.physical_shifting,
    `UV.OpticalMoment.Model.raised_transport,
    `UV.OpticalMoment.Model.rotor_positive,
    `UV.OpticalMoment.Model.seam_calibrated_joint,
    `UV.OpticalMoment.Model.seam_moving_bfv,
    `UV.OpticalMoment.Model.seam_moving_frequencies,
    `UV.OpticalMoment.Model.seam_moving_shifts,
    `UV.OpticalMoment.Model.seam_optical_shifts,
    `UV.OpticalMoment.Model.sector_ratio,
    `UV.OpticalMoment.Model.sector_strict,
    `UV.OpticalMoment.Model.source_graph,
    `UV.OpticalMoment.Model.time_connected,
    `UV.OpticalMoment.Model.uniform_graph,
    `UV.OpticalMoment.Model.vacuum_positive,
    `UV.OpticalMoment.MovingVacuum.reference_bound,
    `UV.OpticalMoment.Rotor.neutral_projection,
    `UV.OpticalMoment.StateTrace.Ends.common,
    `UV.OpticalMoment.StateTrace.Ends.independent,
    `UV.OpticalMoment.StateTrace.Ends.observe,
    `UV.OpticalMoment.StateTrace.Ends.same_kernel,
    `UV.OpticalMoment.StateTrace.Ends.stability,
    `UV.OpticalMoment.StateTrace.all_states,
    `UV.OpticalMoment.StateTrace.both_sources,
    `UV.OpticalMoment.StateTrace.bulk_connected_eq,
    `UV.OpticalMoment.StateTrace.bulk_shared,
    `UV.OpticalMoment.StateTrace.chiral_eq,
    `UV.OpticalMoment.StateTrace.columns,
    `UV.OpticalMoment.StateTrace.common_graph,
    `UV.OpticalMoment.StateTrace.connected_limit,
    `UV.OpticalMoment.StateTrace.dressed_same,
    `UV.OpticalMoment.StateTrace.evaluated,
    `UV.OpticalMoment.StateTrace.exact_tail,
    `UV.OpticalMoment.StateTrace.finite_connected,
    `UV.OpticalMoment.StateTrace.finite_graph_error,
    `UV.OpticalMoment.StateTrace.flight_shared,
    `UV.OpticalMoment.StateTrace.graph_stability,
    `UV.OpticalMoment.StateTrace.least_cost,
    `UV.OpticalMoment.StateTrace.lost_zero,
    `UV.OpticalMoment.StateTrace.magnetic_connected,
    `UV.OpticalMoment.StateTrace.mixed_connected_eq,
    `UV.OpticalMoment.StateTrace.neutral_shared,
    `UV.OpticalMoment.StateTrace.preparation_iff,
    `UV.OpticalMoment.StateTrace.quotient_density,
    `UV.OpticalMoment.StateTrace.reconstruct,
    `UV.OpticalMoment.StateTrace.recover,
    `UV.OpticalMoment.StateTrace.rotor_connected_eq,
    `UV.OpticalMoment.StateTrace.rotor_shared,
    `UV.OpticalMoment.StateTrace.same_read,
    `UV.OpticalMoment.StateTrace.sea_connected_eq,
    `UV.OpticalMoment.StateTrace.sea_shared,
    `UV.OpticalMoment.StateTrace.spatial_shared,
    `UV.PairPlane.Diagonal.Screen.Axes.lift_left,
    `UV.PairPlane.Diagonal.Screen.Axes.lift_right,
    `UV.PairPlane.Diagonal.Screen.Axes.same_residue,
    `UV.PairPlane.Diagonal.Screen.matrix_joint,
    `UV.PairPlane.Diagonal.Screen.projector,
    `UV.PairPlane.Diagonal.Screen.resolvent_slice,
    `UV.PairPlane.Diagonal.Screen.uniform_photon_pole,
    `UV.PairPlane.Diagonal.Screen.unit_polarizations,
    `UV.PairPlane.Diagonal.maxwell_graphs,
    `UV.PairPlane.Diagonal.mixed_graphs,
    `UV.PairPlane.Diagonal.photon_pole,
    `UV.PairPlane.Rooted.joint_integrable,
    `UV.PairPlane.Rooted.paired_root_bound,
    `UV.PairPlane.Rooted.root_coefficient,
    `UV.ParityFinish.determinant_obstruction,
    `UV.ParityFinish.optical_of_physical,
    `UV.ParityFinish.physical_jump,
    `UV.PauliFierz.Charge.mobile_transfer,
    `UV.PhotonBand.Window.central,
    `UV.PhotonBand.Window.gapless,
    `UV.PhotonBand.Window.integrated,
    `UV.PhotonBand.Window.mode_weight,
    `UV.PhotonBand.Window.original_mass,
    `UV.PhotonBand.Window.point,
    `UV.PhotonBand.Window.scaled,
    `UV.PhotonLimit.Cell.Family.Average.low_region,
    `UV.PhotonLimit.Cell.Family.Average.no_gap,
    `UV.PhotonLimit.Cell.Family.Average.no_rate,
    `UV.PhotonLimit.Cell.Family.Average.soft_modes,
    `UV.PhotonLimit.Cell.Family.Average.stationary,
    `UV.PhotonLimit.Cell.Family.Average.uniform_directions,
    `UV.PhotonLimit.Cell.Family.Process.magnetic_positive,
    `UV.PhotonLimit.Cell.closing_uv_pair_bulk,
    `UV.PhotonLimit.Cell.pair_bulk_at,
    `UV.RadialLight.Mode.two_atoms,
    `UV.RadialLight.Mode.unit_speed,
    `UV.RadialLight.unit_speed_radial_light,
    `UV.SectorPlane.Plane.constitutive_vectorial_pole,
    `UV.SlabPhoton.Contact.Book.mixed_along,
    `UV.SlabPhoton.Contact.contacts,
    `UV.SlabPhoton.Cover.magnetic,
    `UV.SlabPhoton.Cover.winding,
    `UV.SlabPhoton.Harmonics.all_positive_mass,
    `UV.SlabPhoton.Harmonics.first_mode,
    `UV.SlabPhoton.Harmonics.fixed_real_charge,
    `UV.SlabPhoton.Periodic.exact_second_difference,
    `UV.SlabPhoton.Vacuum.limiting_form,
    `UV.SlabPhoton.Vacuum.neutral_susceptibility,
    `UV.SlabPhoton.Vacuum.physical_form,
    `UV.SliceFrame.borel_pair,
    `UV.SliceFrame.keeps_pair,
    `UV.SliceFrame.magnetic_sum,
    `UV.SliceFrame.mobile_pair,
    `UV.WilsonForm.AngularVacuum.fixed_realized,
    `UV.WilsonForm.AngularVacuum.flight_independent,
    `UV.WilsonForm.AngularVacuum.moving_bfv,
    `UV.WilsonForm.AngularVacuum.moving_orbit,
    `UV.WilsonForm.AngularVacuum.optical_shifts,
    `UV.WilsonForm.Band.dressed_all,
    `UV.WilsonForm.Decay.Localization.charged_localization,
    `UV.WilsonForm.FlightVacuum.carrier_flight_real_and_orders,
    `UV.WilsonForm.FlightVacuum.vacuum_positive,
    `UV.WilsonForm.Lowest.charged_transfer,
    `UV.WilsonForm.Lowest.endpoints,
    `UV.WilsonForm.Lowest.strict_drop,
    `UV.omega_weyl_charge_identification,
    `UV.repair_hamiltonian_shell
  ]
  for name in names do
    unless Lean.getOriginalConstKind? env name == some .thm do
      throwError "Expected a checked theorem at {name}"
  Lean.logInfo m!"{names.size} theorem entry points checked for 39 manuscript statements"
