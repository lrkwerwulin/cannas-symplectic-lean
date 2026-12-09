import CannasHarness.CodexAIGCMomentMaps
import CannasHarness.CodexAIGCUnnumbered29DualMoment
import CannasHarness.CodexAIGCUnnumbered29ResidualSymplectic

/-! The fundamental derivative and actual global Hamiltonian contraction. -/
set_option autoImplicit false
noncomputable section
open Set Topology Filter CannasHarness.Smooth
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Delzant
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

private theorem ch29Lift_zero (n : ℕ) : ch28TorusLift (0 : Fin n → ℝ) = (1 : Fin n → Circle) := by
  funext i
  simp [ch28TorusLift]

private theorem ch29Derivative_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (p u : E)
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ ↦ f (p + t • u)) (fderiv ℝ f p u) 0 := by
  let K : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight u
  have hline : HasFDerivAt (fun t : ℝ ↦ p + t • u) K 0 := by
    exact (K.hasFDerivAt (x := 0)).const_add p
  have h := hf.hasFDerivAt
  have h' : HasFDerivAt f (fderiv ℝ f p) ((fun t : ℝ ↦ p + t • u) 0) := by simpa using h
  have hd := (h'.comp 0 hline).hasDerivAt
  simpa [Function.comp_def,K] using hd

/-- Chart transport of the actual orbit-map derivative at the identity.
The torus tangent argument is the literal period-one tangent map. -/
theorem ch29ResidualFundamental_mfderiv
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (ht : Function.Surjective (torusProjection v)) (c : Ch29VertexChartData v bounds)
    (p : ch29KernelOrbitQuotient v bounds) (hp : p ∈ (ch29VertexPartialHomeomorph c).source)
    (ξ : Fin n → ℝ) :
    letI := ch29TorusChartedSpace n
    letI := ch29VertexChartedSpace hD hF
    let e := ch29VertexPartialHomeomorph c
    mfderiv 𝓘(ℝ,ch29TorusModel n) 𝓘(ℝ,Fin n → ℂ)
      (fun a ↦ ch29ResidualOnClasses v bounds ht a p) (1 : Fin n → Circle)
      (ch29PeriodOneTangentMap n ξ) =
    mfderiv 𝓘(ℝ,Fin n → ℂ) 𝓘(ℝ,Fin n → ℂ) e.symm (e p)
      (ch29ResidualGenerator c.basis ξ (e p)) := by
  letI := ch29TorusChartedSpace n
  letI := ch29VertexChartedSpace hD hF
  letI := ch29TorusIsManifold n
  letI := ch29VertexIsManifold hD hF
  let E := Fin n → ℂ
  let I := 𝓘(ℝ,E)
  let J := 𝓘(ℝ,ch29TorusModel n)
  let e := ch29VertexPartialHomeomorph c
  let A (a : Fin n → Circle) := ch29ResidualOnClasses v bounds ht a p
  have h0 : A (ch28TorusLift (0 : Fin n → ℝ)) = p := by
    rw [ch29Lift_zero]; exact (ch29ResidualOnClasses_laws v bounds ht).1 p
  have h1 : A 1 = p := (ch29ResidualOnClasses_laws v bounds ht).1 p
  have hAtlas : e ∈ IsManifold.maximalAtlas I ∞ (ch29KernelOrbitQuotient v bounds) :=
    IsManifold.subset_maximalAtlas (I := I) ⟨c,rfl⟩
  have hChart : OpenPartialHomeomorph.MDifferentiable I I e :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hAtlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hAtlas).mdifferentiableOn (by simp)⟩
  have hA : MDifferentiableAt J I A (1 : Fin n → Circle) := by
    have hbase := ch29ResidualOnClasses_jointlySmooth hD hF ht
    have hp' : ContMDiffAt J (J.prod I) ∞ (fun a : Fin n → Circle ↦ (a,p)) 1 :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact (hbase.contMDiffAt.comp _ hp').mdifferentiableAt (by simp)
  have hLift : MDifferentiableAt 𝓘(ℝ,Fin n → ℝ) J
      (ch28TorusLift : (Fin n → ℝ) → Fin n → Circle) 0 :=
    (ch29TorusLift_contMDiff n).contMDiffAt.mdifferentiableAt (by simp)
  have hAt : MDifferentiableAt J I A (ch28TorusLift (0 : Fin n → ℝ)) :=
    (ch29Lift_zero n).symm ▸ hA
  have hC : MDifferentiableAt I I e (A (ch28TorusLift (0 : Fin n → ℝ))) :=
    h0.symm ▸ hChart.mdifferentiableAt hp
  let F : (Fin n → ℝ) → E := e ∘ A ∘ ch28TorusLift
  have hF' : MDifferentiableAt 𝓘(ℝ,Fin n → ℝ) I F 0 := hC.comp 0 (hAt.comp 0 hLift)
  have hcomp := mfderiv_comp (0 : Fin n → ℝ) hC (hAt.comp 0 hLift)
  have hcomp' := mfderiv_comp (0 : Fin n → ℝ) hAt hLift
  have hg : fderiv ℝ F 0 ξ = ch29ResidualGenerator c.basis ξ (e p) := by
    funext i
    let P := (ContinuousLinearMap.proj (R := ℝ) i : E →L[ℝ] ℂ)
    have hP : DifferentiableAt ℝ (P ∘ F) 0 :=
      P.differentiableAt.comp 0 hF'.differentiableAt
    have H := ch29Derivative_line (P ∘ F) 0 ξ hP
    have H' := (ch29ActualResidualCurve_chart_derivative c ht (e p) (e.map_source hp) ξ).2 i
    have hh : fderiv ℝ (P ∘ F) 0 ξ = fderiv ℝ F 0 ξ i := by
      rw [fderiv_comp 0 P.differentiableAt hF'.differentiableAt, P.fderiv]
      rfl
    rw [hh] at H
    apply H.unique
    have hpe : (ch29VertexPartialHomeomorph c).symm (e p) = p := e.left_inv hp
    rw [hpe] at H'
    simpa [Function.comp_def, F, P, A, e] using H'
  have hEq : mfderiv 𝓘(ℝ,Fin n → ℝ) I F 0 = fderiv ℝ F 0 := by
    rw [mfderiv_eq_fderiv] <;> rfl
  have H := congrArg (fun L : (Fin n → ℝ) →L[ℝ] E ↦ L ξ) hcomp
  change (mfderiv 𝓘(ℝ,Fin n → ℝ) I F 0) ξ = _ at H
  rw [hEq] at H
  have H0 := hg.symm.trans H
  rw [hcomp'] at H0
  have H' : ch29ResidualGenerator c.basis ξ (e p) =
      mfderiv I I e p (mfderiv J I A (1 : Fin n → Circle) (ch29PeriodOneTangentMap n ξ)) := by
    have hraw : ch29ResidualGenerator c.basis ξ (e p) =
        mfderiv I I e (A (ch28TorusLift (0 : Fin n → ℝ)))
          (mfderiv J I A (ch28TorusLift (0 : Fin n → ℝ)) (ch29PeriodOneTangentMap n ξ)) := H0
    rw [h0, ch29Lift_zero n] at hraw
    exact hraw
  have Hinv := congrArg (fun L : E →L[ℝ] E ↦
    L (mfderiv J I A (1 : Fin n → Circle) (ch29PeriodOneTangentMap n ξ)))
    (hChart.symm_comp_deriv hp)
  let V : Fin n → ℂ := mfderiv J I A (1 : Fin n → Circle) (ch29PeriodOneTangentMap n ξ)
  change V = mfderiv I I e.symm (e p) (ch29ResidualGenerator c.basis ξ (e p))
  exact Hinv.symm.trans (congrArg (fun x : Fin n → ℂ ↦ mfderiv I I e.symm (e p) x) H'.symm)

/-- The actual residual action, quotient symplectic form and continuous-dual
moment satisfy the project's exact moment-map API. -/
theorem ch29ResidualSmoothAction_isMomentMap
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v)) (ht : Function.Surjective (torusProjection v)) :
    letI := ch29TorusChartedSpace n
    letI := ch29TorusIsManifold n
    letI := ch29VertexChartedSpace hD hF
    letI := ch29VertexIsManifold hD hF
    IsMomentMap (ch29ResidualSmoothAction hD hF ht) (ch29VertexSymplecticForm hD hF)
      (ch29OrbitQuotientDualMoment v bounds hs) := by
  letI := ch29TorusChartedSpace n
  letI := ch29TorusIsManifold n
  letI := ch29VertexChartedSpace hD hF
  letI := ch29VertexIsManifold hD hF
  let I := 𝓘(ℝ,Fin n → ℂ)
  let J := 𝓘(ℝ,ch29TorusModel n)
  let μ := ch29OrbitQuotientDualMoment v bounds hs
  let ψ := ch29ResidualSmoothAction hD hF ht
  let Ω := ch29VertexGlobalForm hD hF
  refine ⟨ch29OrbitQuotientDualMoment_contMDiff hD hF hs, ?_, ?_⟩
  · intro X p U
    change ch29TorusModel n at X
    let ξ := (ch29PeriodOneTangentEquiv n).symm X
    have hX : ch29PeriodOneTangentMap n ξ = X :=
      (ch29PeriodOneTangentEquiv n).apply_symm_apply X
    let c := (ch29VertexPartialHomeomorph_cover hD hF p).choose
    let e := ch29VertexPartialHomeomorph c
    have hp : p ∈ e.source := (ch29VertexPartialHomeomorph_cover hD hF p).choose_spec
    let w := e p
    let u : Fin n → ℂ := mfderiv I I e p U
    have hw : w ∈ e.target := e.map_source hp
    have hpe : e.symm w = p := e.left_inv hp
    let K := mfderiv I I e.symm w
    have hAtlas : e ∈ IsManifold.maximalAtlas I ∞ (ch29KernelOrbitQuotient v bounds) :=
      IsManifold.subset_maximalAtlas (I := I) ⟨c,rfl⟩
    have hChart : OpenPartialHomeomorph.MDifferentiable I I e :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hAtlas).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hAtlas).mdifferentiableOn (by simp)⟩
    have hu : K u = U :=
      congrArg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) ↦ L U) (hChart.symm_comp_deriv hp)
    have hgen : ψ.fundamental X p = K (ch29ResidualGenerator c.basis ξ w) := by
      have h := ch29ResidualFundamental_mfderiv hD hF ht c p hp ξ
      dsimp only at h
      rw [hX] at h
      exact h
    let f (q : ch29KernelOrbitQuotient v bounds) := μ q X
    have hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f := by
      let L : (ch29TorusModel n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
      exact L.contDiff.contMDiff.comp (ch29OrbitQuotientDualMoment_contMDiff hD hF hs)
    have hfAt : MDifferentiableAt I 𝓘(ℝ,ℝ) f (e.symm w) :=
      hf.contMDiffAt.mdifferentiableAt (by simp)
    have hc := hChart.mdifferentiableAt_symm hw
    have HD := (hfAt.comp w hc).differentiableAt
    have hder := ch29Derivative_line (f ∘ e.symm) w u HD
    have hham := ch29OrbitQuotientMoment_eval_globalForm hD hF c hs w u hw ξ
    have hfunc : (fun t : ℝ ↦ (f ∘ e.symm) (w + t • u)) =
        fun t : ℝ ↦ ∑ i, ch29OrbitQuotientMoment v bounds hs (e.symm (w+t • u)) i * ξ i := by
      funext t
      exact ch29PeriodOneMomentDual_apply _ X
    rw [hfunc] at hder
    have heq := hder.unique hham
    have hcl : mfderiv I 𝓘(ℝ,ℝ) (f ∘ e.symm) w = fderiv ℝ (f ∘ e.symm) w := by
      rw [mfderiv_eq_fderiv] <;> rfl
    rw [← hcl, mfderiv_comp w hfAt hc] at heq
    change mfderiv I 𝓘(ℝ,ℝ) f (e.symm w) (K u) =
      Form.eval₂ Ω (e.symm w) (K (ch29ResidualGenerator c.basis ξ w)) (K u) at heq
    rw [hu, ← hgen, hpe] at heq
    exact heq
  · intro g p X
    change μ (ch29ResidualOnClasses v bounds ht g p) X = μ p (adjointAtOne g⁻¹ X)
    have hA : adjointAtOne (D := ch29TorusModel n) g⁻¹ X = X := by
      change mfderiv J J (fun t : Fin n → Circle ↦ g⁻¹ * t * (g⁻¹)⁻¹) 1 X = X
      exact congrArg (fun L : ch29TorusModel n →L[ℝ] ch29TorusModel n ↦ L X)
        (ch29Torus_conj_mfderiv n g⁻¹)
    rw [hA]
    exact congrArg (fun l : ch29TorusModel n →L[ℝ] ℝ ↦ l X)
      (ch29OrbitQuotientDualMoment_invariant v bounds hs ht g p)

/-- The actual residual action on the actual smooth Delzant quotient is
Hamiltonian in the project's bundled definition. -/
theorem ch29ResidualSmoothAction_isHamiltonian
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v)) (ht : Function.Surjective (torusProjection v)) :
    letI := ch29TorusChartedSpace n
    letI := ch29TorusIsManifold n
    letI := ch29VertexChartedSpace hD hF
    letI := ch29VertexIsManifold hD hF
    (ch29ResidualSmoothAction hD hF ht).IsHamiltonian (ch29VertexSymplecticForm hD hF) :=
  ⟨ch29ResidualSmoothAction_isSymplectic hD hF ht, ch29OrbitQuotientDualMoment v bounds hs,
    ch29ResidualSmoothAction_isMomentMap hD hF hs ht⟩

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29ResidualFundamental_mfderiv

#print axioms CannasHarness.Delzant.ch29ResidualSmoothAction_isMomentMap
#print axioms CannasHarness.Delzant.ch29ResidualSmoothAction_isHamiltonian
