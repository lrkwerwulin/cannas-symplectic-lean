import CannasHarness.CodexAIGCReduction
import CannasHarness.CodexAIGCUnnumbered24CrossPoisson
import CannasHarness.CodexAIGCUnnumbered18
import CannasHarness.CodexAIGCUnnumbered26InverseContraction
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.LocallyConstant.Basic

/-! Cannas da Silva §24.1 PDF155:b004–005:
native moment conservation along the actual Hamiltonian integral curves
is equivalent to infinitesimal invariance, and to whole-group invariance
for a connected group. No unrestricted disconnected converse is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology Function ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch24NativeNoether
open Ch24ProductMoment

section Derivative

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem constant_on_integralCurve_Icc
    (X : (p : M) → TangentSpace 𝓘(ℝ,E) p)
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hd : ∀ p, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p (X p) = 0)
    (γ : ℝ → M) (a b : ℝ) (hγ : IsMIntegralCurveOn (I := 𝓘(ℝ,E)) γ X (Icc a b))
    (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) : f (γ s) = f (γ t) := by
  by_cases hab : a < b
  · have hzero (u : ℝ) (hu : u ∈ Icc a b) :
        HasFDerivWithinAt (f ∘ γ) (0 : ℝ →L[ℝ] ℝ) (Icc a b) u := by
      have h := (hf.mdifferentiableAt (x := γ u) (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt u (hγ u hu)
      let F : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (γ u)
      let v : E := X (γ u)
      have hF : HasFDerivWithinAt (f ∘ γ) (F.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) (Icc a b) u :=
        h.hasFDerivWithinAt
      have hcomp : F.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) = 0 := by
        apply ContinuousLinearMap.ext
        intro r
        change F ((1 : ℝ →L[ℝ] ℝ) r • v) = 0
        rw [map_smul, show F v = 0 from hd _,smul_zero]
      rwa [hcomp] at hF
    exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hzero u hu).differentiableWithinAt)
      (fun u hu ↦ (hzero u hu).fderivWithin ((uniqueDiffOn_Icc hab) u hu)) hs ht
  · have hst : s = t := le_antisymm (hs.2.trans ((not_lt.mp hab).trans ht.1))
      (ht.2.trans ((not_lt.mp hab).trans hs.1))
    rw [hst]

private theorem derivative_along_of_constOn_integralCurves
    (X : SmoothVectorField E M) (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hc : ∀ (γ : ℝ → M) (a b : ℝ),
      IsMIntegralCurveOn (I := 𝓘(ℝ,E)) γ X.atPoint (Icc a b) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f (γ s) = f (γ t)) (p : M) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p (X.atPoint p) = 0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨γ,hγ₀,hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (t₀ := (0 : ℝ)) (x₀ := p) (X.smooth.contMDiffAt.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  obtain ⟨r,hr,hball⟩ := isMIntegralCurveAt_iff'.mp hγ
  have hsub : Icc (-(r/2)) (r/2) ⊆ Metric.ball (0 : ℝ) r := by
    intro t ht
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hI : IsMIntegralCurveOn (I := 𝓘(ℝ,E)) γ X.atPoint (Icc (-(r/2)) (r/2)) :=
    fun t ht ↦ (hball t (hsub ht)).mono hsub
  have h0 : (0 : ℝ) ∈ Ioo (-(r/2)) (r/2) := ⟨by linarith,by linarith⟩
  have he : (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ f (γ 0)) := by
    filter_upwards [Ioo_mem_nhds h0.1 h0.2] with t ht
    exact hc γ _ _ hI t ⟨ht.1.le,ht.2.le⟩ 0 ⟨h0.1.le,h0.2.le⟩
  have hγAt : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X.atPoint (γ 0))) := hγ.hasMFDerivAt
  have hraw := (hf.mdifferentiableAt (x := γ 0) (by simp)).hasMFDerivAt.comp 0 hγAt
  let d : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (γ 0)
  let v : E := X.atPoint (γ 0)
  have hF : HasFDerivAt (f ∘ γ) (d.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) 0 :=
    hraw.hasFDerivAt
  have hZ := hF.fderiv.symm.trans (he.fderiv_eq.trans (fderiv_const_apply (f (γ 0))))
  have hval : d v = 0 := by
    have h := congrArg (fun A : ℝ →L[ℝ] ℝ ↦ A 1) hZ
    simpa [ContinuousLinearMap.comp_apply] using h
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (γ 0) (X.atPoint (γ 0)) = 0 at hval
  rwa [hγ₀] at hval

end Derivative

section Noether
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (w₀ : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)

private theorem noether_directional_sign (h : IsMomentMap ψ w₀ μ)
    (f : M → ℝ) (X : D) (p : M) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p (hamiltonianVector w₀ f p) =
      -mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p (ψ.fundamental X p) := by
  rw [h.hamiltonian X p, mfderiv_eq_symplectic_hamiltonianVector]
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := w₀.form p
  let v : E := ψ.fundamental X p
  let w : E := hamiltonianVector w₀ f p
  change A ![v,w] = -A ![w,v]
  have h := A.toAlternatingMap.map_swap (v := ![w,v]) (by decide : (0 : Fin 2) ≠ 1)
  have he : (![w,v] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![v,w] := by
    funext j
    fin_cases j <;> rfl
  change A ((![w,v] : Fin 2 → E) ∘ Equiv.swap 0 1) = -A ![w,v] at h
  rwa [he] at h

/-- Conservation along every actual Hamiltonian interval is equivalent
to infinitesimal invariance, without any connectedness assumption. -/
theorem noether_infinitesimal_iff (h : IsMomentMap ψ w₀ μ) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) :
    (∀ (X : D) (p : M), mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p (ψ.fundamental X p) = 0) ↔
      MomentMapConserved w₀ μ f := by
  constructor
  · intro hi γ a b hγ s hs t ht
    apply ContinuousLinearMap.ext
    intro X
    have hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun p ↦ μ p X) :=
      h.smooth.clm_apply contMDiff_const
    exact constant_on_integralCurve_Icc (hamiltonianVector w₀ f) (fun p ↦ μ p X) hμ
      (fun p ↦ by rw [noether_directional_sign ψ w₀ μ h f X p,hi X p,neg_zero]; rfl) γ a b hγ s hs t ht
  · intro hc X p
    obtain ⟨Y,hY,_⟩ := Ch26HamiltonianExact.hamiltonianVector_hasSmoothRepresentative w₀ ⟨f,hf⟩
    have hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun p ↦ μ p X) :=
      h.smooth.clm_apply contMDiff_const
    have hder := derivative_along_of_constOn_integralCurves Y (fun p ↦ μ p X) hμ
      (fun γ a b hγ s hs t ht ↦ by
        rw [hY] at hγ
        exact congrArg (fun L : D →L[ℝ] ℝ ↦ L X) (hc γ a b hγ s hs t ht)) p
    rw [hY,noether_directional_sign ψ w₀ μ h f X p] at hder
    exact neg_eq_zero.mp hder

/-- The printed forward implication works for an arbitrary group. -/
theorem noether_conservation_of_invariant (h : IsMomentMap ψ w₀ μ) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (hi : ψ.IsIntegralOfMotion f) :
    MomentMapConserved w₀ μ f :=
  (noether_infinitesimal_iff ψ w₀ μ h f hf).mp
    (differential_fundamental_eq_zero_of_invariant ψ hf hi)

#print axioms noether_infinitesimal_iff
#print axioms noether_conservation_of_invariant
end Noether
section Connected

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private def nativeRightTranslation (g : G) : G ≃ₘ⟮𝓘(ℝ,D),𝓘(ℝ,D)⟯ G where
  toEquiv := Equiv.mulRight g
  contMDiff_toFun := contMDiff_id.mul contMDiff_const
  contMDiff_invFun := contMDiff_id.mul contMDiff_const

private theorem scalar_locallyConstant_of_mfderiv_zero (f : G → ℝ)
    (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ f)
    (hd : ∀ g, mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) f g = 0) :
    IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_exists_open f).mpr
  intro g
  let c := chartAt D g
  let y := c g
  have hg : g ∈ c.source := mem_chart_source D g
  have hy : y ∈ c.target := c.map_source hg
  have hc : c.MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,D) := mdifferentiable_chart g
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp c.open_target y hy
  let V := Metric.ball y r
  have hyV : y ∈ V := Metric.mem_ball_self hr
  let U := c.source ∩ c ⁻¹' V
  have hU : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hdg (z : D) (hz : z ∈ V) : HasFDerivAt (f ∘ c.symm) (0 : D →L[ℝ] ℝ) z := by
    have h := (hf.mdifferentiableAt (x := c.symm z) (by simp)).hasMFDerivAt.comp z
      ((hc.mdifferentiableAt_symm (hsub hz)).hasMFDerivAt)
    rw [hd (c.symm z),ContinuousLinearMap.zero_comp] at h
    exact h.hasFDerivAt
  refine ⟨U,hU,⟨hg,hyV⟩,?_⟩
  intro x hx
  have hconst : (f ∘ c.symm) (c x) = (f ∘ c.symm) y :=
    (convex_ball y r).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hdg z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hdg z hz).hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffWithinAt hz)) hx.2 hyV
  change f (c.symm (c x)) = f (c.symm (c g)) at hconst
  rwa [c.left_inv hx.1,c.left_inv hg] at hconst

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Without a connectedness assumption, infinitesimal invariance makes the
orbitwise scalar function genuinely locally constant on the group. -/
theorem orbitValue_locallyConstant_of_infinitesimal
    (ψ : SmoothAction D G E M) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hi : ∀ (X : D) (p : M), mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p (ψ.fundamental X p) = 0)
    (p : M) : IsLocallyConstant (fun g ↦ f (ψ.action g p)) := by
  let A (q : M) : G → M := fun g ↦ ψ.action g q
  let B (q : M) : G → ℝ := f ∘ A q
  have hA (q : M) : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (A q) :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hB (q : M) : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ (B q) := hf.comp (hA q)
  have hd₁ (q : M) : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) (B q) (1 : G) = 0 := by
    have he := mfderiv_comp (1 : G) (hf.mdifferentiableAt (x := A q 1) (by simp))
      ((hA q).mdifferentiableAt (by simp))
    have hq : A q (1 : G) = q := ψ.one q
    rw [hq] at he
    change (show D →L[ℝ] ℝ from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) (B q) (1 : G)) = 0
    rw [he]
    apply ContinuousLinearMap.ext
    intro X
    exact hi X q
  apply scalar_locallyConstant_of_mfderiv_zero (B p) (hB p)
  intro g
  let R := nativeRightTranslation (D := D) g
  have he : B p ∘ R = B (ψ.action g p) :=
    funext fun k ↦ congrArg f (ψ.mul k g p)
  have hR : R (1 : G) = g := one_mul g
  have hh := mfderiv_comp (1 : G) ((hB p).mdifferentiableAt (x := R 1) (by simp))
    (R.contMDiff_toFun.mdifferentiableAt (by simp))
  rw [he,hd₁,hR] at hh
  let L : D ≃L[ℝ] D := R.mfderivToContinuousLinearEquiv (by simp) (1 : G)
  let T : D →L[ℝ] ℝ := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) (B p) g
  change (0 : D →L[ℝ] ℝ) = T.comp L.toContinuousLinearMap at hh
  change T = 0
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := L.surjective u
  exact (congrArg (fun A : D →L[ℝ] ℝ ↦ A v) hh).symm

/-- The full Noether equivalence on the actual curves, with the
connectedness needed for its whole-group converse. -/
theorem noether_iff_of_connected [ConnectedSpace G]
    (ψ : SmoothAction D G E M) (w₀ : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (h : IsMomentMap ψ w₀ μ) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) :
    ψ.IsIntegralOfMotion f ↔ MomentMapConserved w₀ μ f := by
  refine ⟨noether_conservation_of_invariant ψ w₀ μ h f hf,?_⟩
  intro hc g p
  have hi := (noether_infinitesimal_iff ψ w₀ μ h f hf).mpr hc
  have ho := orbitValue_locallyConstant_of_infinitesimal ψ f hf hi p
  have hEq := ho.apply_eq_of_preconnectedSpace g (1 : G)
  change f (ψ.action g p) = f (ψ.action 1 p) at hEq
  rwa [ψ.one] at hEq

/-- For disconnected groups the checked converse still gives invariance
under every element of the actual identity component. -/
theorem noether_invariant_on_identityComponent
    (ψ : SmoothAction D G E M) (w₀ : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (h : IsMomentMap ψ w₀ μ) (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (hc : MomentMapConserved w₀ μ f)
    (g : G) (hg : g ∈ connectedComponent (1 : G)) (p : M) :
    f (ψ.action g p) = f p := by
  have hi := (noether_infinitesimal_iff ψ w₀ μ h f hf).mpr hc
  have ho := orbitValue_locallyConstant_of_infinitesimal ψ f hf hi p
  have hEq := ho.apply_eq_of_isPreconnected isPreconnected_connectedComponent hg mem_connectedComponent
  change f (ψ.action g p) = f (ψ.action 1 p) at hEq
  rwa [ψ.one] at hEq

#print axioms noether_invariant_on_identityComponent
#print axioms orbitValue_locallyConstant_of_infinitesimal
#print axioms noether_iff_of_connected
end Connected
end CannasHarness.Smooth.Ch24NativeNoether
