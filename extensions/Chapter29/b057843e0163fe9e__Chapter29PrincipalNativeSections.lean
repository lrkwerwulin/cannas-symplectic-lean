import CannasHarness.CodexAIGCReduction

/-! True smooth sections through every total-space point and genuine
native derivative right inverses, extracted from actual principal
trivializations. No submersion or section witness is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29PrincipalNativeSections
open CannasHarness.Smooth
variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] 
  [NormedAddCommGroup E] [NormedSpace ℝ E] 
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] 
  [TopologicalSpace M] [ChartedSpace E M] 
  [TopologicalSpace B] [ChartedSpace F B] 
  {psi : SmoothAction D G E M} {pi0 : M→B}

/-- A genuine smooth local section THROUGH ANY specified original
point, not just a section through some point of its fiber. -/
theorem principal_local_section_through (hP : IsPrincipalBundle (F := F) psi pi0) (p : M) :
    ∃U : Set B,IsOpen U∧pi0 p∈U∧∃s : B→M,
      ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U∧s (pi0 p)=p∧
      ∀b∈U,pi0 (s b)=b := by
  rcases hP.locally_trivial (pi0 p) with ⟨U,hU,hp,e,heS,heT,_he,heInv,hePi,_heAct⟩
  have hpS : p∈e.source := by simpa only [heS,mem_preimage] using hp
  let g0 := (e p).2
  let s : B→M := fun b↦e.symm (b,g0)
  have ht (b : B) (hb : b∈U) : (b,g0)∈e.target := by
    rw [heT];exact ⟨hb,mem_univ _⟩
  have hs : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U :=
    heInv.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun b hb↦ht b hb)
  refine ⟨U,hU,hp,s,hs,?_,?_⟩
  · have heq : (pi0 p,g0)=e p := Prod.ext (hePi p hpS).symm rfl
    change e.symm (pi0 p,g0)=p
    rw [heq];exact e.left_inv hpS
  · intro b hb
    have hin : s b∈e.source := e.map_target (ht b hb)
    have heq : (e (s b)).1=b := congrArg Prod.fst (e.right_inv (ht b hb))
    exact (hePi (s b) hin).symm.trans heq

/-- Every actual projection differential has a true native continuous
linear right inverse, obtained by differentiating the constructed local
section through THAT point. -/
theorem principal_projection_mfderiv_rightInverse
    (hP : IsPrincipalBundle (F := F) psi pi0) (p : M) :
    ∃L : TangentSpace 𝓘(ℝ,F) (pi0 p)→L[ℝ]TangentSpace 𝓘(ℝ,E) p,
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) pi0 p).comp L=ContinuousLinearMap.id ℝ _ := by
  rcases principal_local_section_through hP p with ⟨U,hU,hp,s,hs,hsp,hsPi⟩
  have hsD := (hs.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hpD := hP.projection_smooth.mdifferentiableAt (x := s (pi0 p)) (by simp)
  have hEq : pi0∘s=ᶠ[𝓝 (pi0 p)] id := by
    filter_upwards [hU.mem_nhds hp] with b hb
    exact hsPi b hb
  have hId := (hasMFDerivAt_id (I := 𝓘(ℝ,F)) (pi0 p)).congr_of_eventuallyEq hEq
  have hD : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) pi0 (s (pi0 p))).comp
      (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s (pi0 p))=ContinuousLinearMap.id ℝ _ := by
    rw [←mfderiv_comp (pi0 p) hpD hsD]
    exact hId.mfderiv
  refine ⟨mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s (pi0 p),?_⟩
  rw [hsp] at hD
  exact hD

/-- True native surjectivity at EVERY original total-space point. -/
theorem principal_projection_mfderiv_surjective
    (hP : IsPrincipalBundle (F := F) psi pi0) (p : M) :
    Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) pi0 p) := by
  rcases principal_projection_mfderiv_rightInverse hP p with ⟨L,hL⟩
  intro v
  refine ⟨L v,?_⟩
  exact congrArg (fun A : TangentSpace 𝓘(ℝ,F) (pi0 p)→L[ℝ]TangentSpace 𝓘(ℝ,F) (pi0 p)↦A v) hL

end CannasHarness.Chapter29PrincipalNativeSections
