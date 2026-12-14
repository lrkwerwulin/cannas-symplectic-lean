import CannasHarness.Chapter11ActualRadialPointwiseLimits

/-! Independent literal checks for the actual finite mesh step in the
same closed-covector star-domain proof. No integration assumptions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3700000
noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
open CannasHarness.Smooth.Ch11ActualRadialMesh

theorem raw_literal_equal_mesh_true_derivative_error
    {N : ℕ} (hN : 0 < N) (f f' : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    {ε : ℝ}
    (hε : ∀ k < N, ∀ t ∈ Icc ((k : ℝ)/N) ((↑(k+1) : ℝ)/N),
      ‖f' t - f' ((k : ℝ)/N)‖ ≤ ε) :
    ‖f 1 - f 0 - (1/(N : ℝ)) • ∑ k ∈ Finset.range N, f' ((k : ℝ)/N)‖ ≤ ε :=
  actual_equal_mesh_ftc_error hN hf hε

theorem raw_literal_uniform_compact_family_endpoint
    {P : Type*} [MetricSpace P] {K : Set P} (hK : IsCompact K)
    (F D : P × ℝ → ℝ)
    (hD : ContinuousOn D (K ×ˢ Icc (0 : ℝ) 1))
    (hf : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun z => F (x,z)) (D (x,t)) t) :
    TendstoUniformlyOn
      (fun n : ℕ => fun x : P => (1 / (↑(n+1) : ℝ)) •
        ∑ k ∈ Finset.range (n+1), D (x,(k : ℝ)/(↑(n+1) : ℝ)))
      (fun x => F (x,1) - F (x,0)) atTop K :=
  actual_equal_mesh_uniform_on_compact_parameters hK hD hf

abbrev V3 := Fin 3 → ℝ
abbrev Cov3 := V3 →L[ℝ] ℝ

theorem raw_finite_radial_gradient_and_pointwise_scalar_limit
    (A : V3 → Cov3) {U : Set V3} (hU : IsOpen U) (p x : V3)
    (hstar : StarConvex ℝ p U) (hx : x ∈ U) (hA : ContDiffOn ℝ ∞ A U)
    (hc : ∀ y ∈ U, ∀ v w, fderiv ℝ A y v w = fderiv ℝ A y w v)
    (n : ℕ) :
    HasFDerivAt (actualFiniteRadialPotential A p n) (actualFiniteRadialGradient A p n x) x ∧
      Tendsto (fun m : ℕ => actualFiniteRadialPotential A p m x) atTop
        (𝓝 (actualLimitRadialPotential A p x)) :=
  ⟨actual_finite_radial_potential_has_true_gradient hU hstar hx hA hc n,
    actual_finite_radial_potentials_converge_on_star_domain hU hstar hx hA hc⟩

#print axioms raw_literal_equal_mesh_true_derivative_error
#print axioms raw_literal_uniform_compact_family_endpoint
#print axioms raw_finite_radial_gradient_and_pointwise_scalar_limit

