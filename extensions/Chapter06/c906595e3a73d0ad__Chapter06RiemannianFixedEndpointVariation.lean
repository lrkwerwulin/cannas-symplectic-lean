import CannasHarness.Chapter06RiemannianEndpointFirstVariation
import CannasHarness.Chapter06RiemannianExponentialEndpoint

/-! Construct the real variations with fixed terminal point and any
given differentiable base curve, using the actual endpoint-pair inverse
near the zero section. No differentiable choice of solutions is assumed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Set E} {g : E → Gram E} {x : E}

theorem SprayFlowGerm.endpointPair_regular_near_zero
    (A : SprayFlowGerm U g x) {q : E} (hq : (q,0) ∈ A.unitDomain) :
    ∃ (e : OpenPartialHomeomorph (E × E) (E × E)) (S : Set (E × E)),
      IsOpen S ∧ (q,0) ∈ S ∧ S ⊆ e.source ∩ A.unitDomain ∧
      (e : (E × E) → E × E) = (fun z => (z.1,A.exp z)) ∧
      ∀ z ∈ S, ContDiffAt ℝ 1 e.symm (e z) := by
  obtain ⟨e,hs,_,he,hInv⟩ := A.endpointPair_localInverse hq
  obtain ⟨V,hV,hC⟩ := hInv.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨N,hNV,hNo,hNq⟩ := mem_nhds_iff.mp hV
  let S := (e.source ∩ e ⁻¹' N) ∩ A.unitDomain
  have hS : IsOpen S :=
    (e.continuousOn.isOpen_inter_preimage e.open_source hNo).inter A.unitDomain_open
  have hEq : e (q,0) = (q,q) := by
    rw [he]
    change (q,A.exp (q,0)) = (q,q)
    rw [A.exp_zero hq]
  have hsZ : (q,0) ∈ S := ⟨⟨hs,show e (q,0) ∈ N from hEq.symm ▸ hNq⟩,hq⟩
  exact ⟨e,S,hS,hsZ,fun _ hz => ⟨hz.1.1,hz.2⟩,he,
    fun _ hz => (hC.mono hNV).contDiffAt (hNo.mem_nhds hz.1.2)⟩

theorem SprayFlowGerm.fixed_endpoint_variation_at_regular_pair
    (h : IsSmoothChartMetric U g) (A : SprayFlowGerm U g x)
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (he : (e : (E × E) → E × E) = (fun z => (z.1,A.exp z)))
    {z : E × E} (hz : z ∈ A.unitDomain) (hze : z ∈ e.source)
    (hS : ContDiffAt ℝ 1 e.symm (e z))
    {β : ℝ → E} {u : E} (hβ : HasDerivAt β u 0) (hβ0 : β 0 = z.1) :
    ∃ Z : ℝ → E × E, Z 0 = z ∧
      (∀ᶠ t in 𝓝 (0:ℝ), Z t ∈ A.unitDomain ∧ (Z t).1 = β t ∧ A.exp (Z t) = A.exp z) ∧
      HasDerivAt (phaseEnergy g ∘ Z) (-2 * g z.1 z.2 u) 0 := by
  let J : ℝ → E × E := fun t => (β t,A.exp z)
  let Z : ℝ → E × E := e.symm ∘ J
  let w := fderiv ℝ e.symm (e z) (u,0)
  have hJ : HasDerivAt J (u,0) 0 := hβ.prodMk (hasDerivAt_const 0 (A.exp z))
  have hJ0 : J 0 = e z := by
    rw [he]
    exact congrArg (fun a => (a,A.exp z)) hβ0
  have hZ0 : Z 0 = z := by
    change e.symm (J 0) = z
    rw [hJ0]
    exact e.left_inv hze
  have hZ : HasDerivAt Z w 0 :=
    (hS.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hJ hJ0.symm
  have hT : ∀ᶠ t in 𝓝 (0:ℝ), J t ∈ e.target := hJ.continuousAt.preimage_mem_nhds
    (hJ0.symm ▸ e.open_target.mem_nhds (e.map_source hze))
  have hU : ∀ᶠ t in 𝓝 (0:ℝ), Z t ∈ A.unitDomain := hZ.continuousAt.preimage_mem_nhds
    (hZ0.symm ▸ A.unitDomain_open.mem_nhds hz)
  have hEnd : ∀ᶠ t in 𝓝 (0:ℝ), (Z t).1 = β t ∧ A.exp (Z t) = A.exp z := by
    filter_upwards [hT] with t ht
    have hh : e (Z t) = J t := e.right_inv ht
    rw [he] at hh
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  have hZfst : HasDerivAt (fun t => (Z t).1) w.1 0 := hZ.fst
  have hW : w.1 = u :=
    (hZfst.congr_of_eventuallyEq (hEnd.mono fun _ ht => ht.1.symm)).unique hβ
  have hExp : HasDerivAt (A.exp ∘ Z) (fderiv ℝ A.exp z w) 0 :=
    ((A.exp_smooth.contDiffAt (A.unitDomain_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hZ hZ0.symm
  have hE : fderiv ℝ A.exp z w = 0 :=
    (hExp.congr_of_eventuallyEq (hEnd.mono fun _ ht => ht.2.symm)).unique
      (hasDerivAt_const 0 (A.exp z))
  have hs : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hq : z.1 ∈ U := by simpa only [A.unitPhase_initial hz] using A.unitPhase_stays hz hs
  have hd := (phaseEnergy_derivable h hq).comp_hasDerivAt_of_eq 0 hZ hZ0.symm
  have hF := A.energy_endpoint_first_variation h hz w
  rw [hE,hW,map_zero,zero_sub] at hF
  have hNeg : fderiv ℝ (phaseEnergy g) z w = -2 * g z.1 z.2 u := by linarith
  exact ⟨Z,hZ0, hU.and hEnd,hNeg ▸ hd⟩

/-- Around every zero phase the actual flow admits genuine fixed-terminal
variations for all differentiable base directions, with the exact
boundary derivative of energy. -/
theorem SprayFlowGerm.exists_fixed_endpoint_variations_near_zero
    (h : IsSmoothChartMetric U g) (A : SprayFlowGerm U g x) {q : E} (hq : (q,0) ∈ A.unitDomain) :
    ∃ S : Set (E × E), IsOpen S ∧ (q,0) ∈ S ∧
      ∀ z ∈ S, ∀ (β : ℝ → E) (u : E), HasDerivAt β u 0 → β 0 = z.1 →
      ∃ Z : ℝ → E × E, Z 0 = z ∧
        (∀ᶠ t in 𝓝 (0:ℝ), Z t ∈ A.unitDomain ∧ (Z t).1 = β t ∧ A.exp (Z t) = A.exp z) ∧
        HasDerivAt (phaseEnergy g ∘ Z) (-2 * g z.1 z.2 u) 0 := by
  obtain ⟨e,S,hS,h0,hSub,hE,hC⟩ := A.endpointPair_regular_near_zero hq
  exact ⟨S,hS,h0,fun z hz _ _ hB hB0 =>
    A.fixed_endpoint_variation_at_regular_pair h e hE (hSub hz).2 (hSub hz).1 (hC z hz) hB hB0⟩

#print axioms SprayFlowGerm.endpointPair_regular_near_zero
#print axioms SprayFlowGerm.fixed_endpoint_variation_at_regular_pair
#print axioms SprayFlowGerm.exists_fixed_endpoint_variations_near_zero
end CannasHarness.Smooth.Ch06RiemannianCoordinates
