import CannasHarness.Chapter22ActualMomentBasisCriterion

/-! Cannas §22.1 p.134, torus. Compactness and connectedness of the
actual group force the scalar translation defect to vanish. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch22MomentBasis

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IG" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IDual" => 𝓘(ℝ,D →L[ℝ] ℝ)

section Local
omit [FiniteDimensional ℝ D] [CommGroup G] in
private theorem loc_const_on_group (f : G → ℝ) (hs : ContMDiff IG IR ∞ f)
    (h : ∀ p, mfderiv IG IR f p = 0) : IsLocallyConstant f := by
  apply ((IsLocallyConstant.tfae f).out 0 4).mpr
  intro p
  let e := chartAt D p
  have hp : p ∈ e.source := mem_chart_source D p
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  have hm : e.MDifferentiable IG IG := mdifferentiable_chart (I := IG) p
  let F : D → ℝ := f ∘ e.symm
  have hF (x : D) (hx : x ∈ Metric.ball (e p) ε) : MDifferentiableAt IG IR F x :=
    (hs.mdifferentiableAt (by simp)).comp x (hm.mdifferentiableAt_symm (hball hx))
  have hzero (x : D) (hx : x ∈ Metric.ball (e p) ε) : fderiv ℝ F x = 0 := by
    rw [← mfderiv_eq_fderiv,mfderiv_comp x (hs.mdifferentiableAt (by simp))
      (hm.mdifferentiableAt_symm (hball hx)),h (e.symm x),ContinuousLinearMap.zero_comp]
  have hc : Set.EqOn F (fun _ : D => F (e p)) (Metric.ball (e p) ε) :=
    Metric.isOpen_ball.eqOn_of_fderiv_eq (convex_ball (e p) ε).isPreconnected
      (fun x hx => (mdifferentiableAt_iff_differentiableAt.mp (hF x hx)).differentiableWithinAt)
      (differentiableOn_const _) (fun x hx => by simp [hzero x hx])
      (Metric.mem_ball_self hε) rfl
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e p) ε,
    e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball,
    ⟨hp,Metric.mem_ball_self hε⟩,?_⟩
  intro q hq
  simpa only [F,Function.comp_apply,e.left_inv hp,e.left_inv hq.1] using hc hq.2
end Local

variable [ConnectedSpace G]
variable (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
  (X : D) (H : M → ℝ)

def orbitDrift (p : M) (g : G) : ℝ := H (ψ.action g p) - H p

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [ConnectedSpace G] in
theorem orbitDrift_continuous (hH : ContMDiff IM IR ∞ H) (p : M) : Continuous (orbitDrift ψ H p) := by
  have hs : ContMDiff IG IM ∞ (fun g => ψ.action g p) :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  exact (hH.continuous.comp hs.continuous).sub continuous_const

omit [FiniteDimensional ℝ D] in
include hψ in
theorem orbitDrift_independent_of_point_on_orbit (hH : ContMDiff IM IR ∞ H)
    (hEq : ∀ p (v : E), mfderiv IM IR H p v = w.form.eval₂ p (ψ.fundamental X p) v)
    (p : M) (g h : G) :
    orbitDrift ψ H (ψ.action h p) g = orbitDrift ψ H p g := by
  let k : M → ℝ := fun q => H (ψ.action g q) - H q
  let o : G → M := fun a => ψ.action a p
  have ha : ContMDiff IM IM ∞ (ψ.action g) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hk : ContMDiff IM IR ∞ k := (hH.comp ha).sub hH
  have ho : ContMDiff IG IM ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hz (a : G) : mfderiv IG IR (k ∘ o) a = 0 := by
    rw [mfderiv_comp a (hk.mdifferentiableAt (by simp)) (ho.mdifferentiableAt (by simp)),
      scalar_drift_differential_zero ψ w hψ X H hH hEq g (o a),ContinuousLinearMap.zero_comp]
  have hc := (loc_const_on_group (k ∘ o) (hk.comp ho) hz).apply_eq_of_preconnectedSpace h 1
  change k (ψ.action h p) = k (ψ.action 1 p) at hc
  rw [ψ.one] at hc
  exact hc

omit [FiniteDimensional ℝ D] in
include hψ in
theorem orbitDrift_additive (hH : ContMDiff IM IR ∞ H)
    (hEq : ∀ p (v : E), mfderiv IM IR H p v = w.form.eval₂ p (ψ.fundamental X p) v)
    (p : M) (g h : G) :
    orbitDrift ψ H p (g*h) = orbitDrift ψ H p g + orbitDrift ψ H p h := by
  rw [← orbitDrift_independent_of_point_on_orbit ψ w hψ X H hH hEq p g h, orbitDrift,
    orbitDrift,orbitDrift, ψ.mul]
  abel

variable [CompactSpace G]
omit [FiniteDimensional ℝ D] in
include hψ in
theorem compact_orbit_drift_zero (hH : ContMDiff IM IR ∞ H)
    (hEq : ∀ p (v : E), mfderiv IM IR H p v = w.form.eval₂ p (ψ.fundamental X p) v)
    (p : M) (g : G) : orbitDrift ψ H p g = 0 := by
  let f := orbitDrift ψ H p
  have ha (k a : G) : f (k*a) = f k + f a := orbitDrift_additive ψ w hψ X H hH hEq p k a
  obtain ⟨a,_,hm⟩ := isCompact_univ.exists_isMaxOn (s := (univ : Set G))
    ⟨1,trivial⟩ (orbitDrift_continuous ψ H hH p).continuousOn
  have nonpos (k : G) : f k ≤ 0 := by
    have h := (isMaxOn_iff.mp hm) (k*a) (mem_univ _)
    change f (k*a) ≤ f a at h
    rw [ha] at h
    linarith
  have h0 : f 1 = 0 := by simp [f,orbitDrift,ψ.one]
  have hi : f g + f g⁻¹ = 0 := by rw [← ha,mul_inv_cancel,h0]
  linarith [nonpos g,nonpos g⁻¹]

variable {κ : Type*} (b : Module.Basis κ ℝ D) (μ : M → D →L[ℝ] ℝ)
omit [FiniteDimensional ℝ D] in
include hψ in
theorem moment_map_iff_basis_only :
    IsMomentMap ψ w μ ↔ ContMDiff IM IDual ∞ μ ∧
      ∀ i p (v : E), mfderiv IM IR (fun q => μ q (b i)) p v =
        w.form.eval₂ p (ψ.fundamental (b i) p) v := by
  constructor
  · intro hm
    exact ⟨hm.smooth,fun i => hm.hamiltonian (b i)⟩
  · rintro ⟨hμ,h⟩
    have hall := moment_eq_all_of_basis b ψ w μ hμ h
    refine ⟨hμ,hall,?_⟩
    intro g p Y
    let Z : D := Y
    have hs : ContMDiff IM IR ∞ (fun x => μ x Z) :=
      (ContinuousLinearMap.apply ℝ ℝ Z).contMDiff.comp hμ
    rw [abelian_adjointAtOne]
    exact sub_eq_zero.mp (compact_orbit_drift_zero ψ w hψ Z (fun x => μ x Z) hs (hall Z) p g)

#print axioms orbitDrift_continuous
#print axioms orbitDrift_independent_of_point_on_orbit
#print axioms orbitDrift_additive
#print axioms compact_orbit_drift_zero
#print axioms moment_map_iff_basis_only
end CannasHarness.Smooth.Ch22MomentBasis
