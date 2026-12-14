import CannasHarness.Chapter30MarkedConstructedLocalSmoothComparison

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 640000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Manifold Topology

private abbrev L := Fin 1 → ℝ
private abbrev X := ℝ × ℝ
private abbrev Y := ℝ × L
private abbrev ΩX := X [⋀^Fin 2]→L[ℝ] ℝ
private abbrev ΩY := Y [⋀^Fin 2]→L[ℝ] ℝ

private def coord : Y ≃L[ℝ] X :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ))

private def affineA (_ : ℝ) : X ≃L[ℝ] Y := coord.symm

private theorem affineAtMark (u : ℝ) : coord.symm (u,(0:ℝ)) = (u,(0:L)) := rfl

private theorem affineJet_eq_model : markedAffineJet affineA = (coord.symm : X → Y) := by
  funext p
  change (p.1,(0:L)) + coord.symm (0,p.2) = coord.symm p
  rw [← affineAtMark,← map_add]
  congr 1
  exact Prod.ext (add_zero p.1) (zero_add p.2)

private def seed : X →L[ℝ] (X →L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def areaX : ΩX := markedExteriorOne (fun p : X => seed p) 0

private theorem area_slots (u v : X) : areaX ![u,v] = u.1*v.2-v.1*u.2 := by
  rw [areaX,markedExteriorOne_on_slots seed.hasFDerivAt,markedOneDerivativePair_apply]
  rfl

private theorem area_value : areaX ![((1:ℝ),0),(0,1)] = 1 := by
  norm_num [area_slots]

private def form₀ (_ : X) : ΩX := areaX
private def form₁ (q : Y) : ΩY :=
  (1+(coord q).2^2) • (areaX.compContinuousLinearMap (coord : Y →L[ℝ] X))

private theorem form₁_on_image (p : X) (w : Fin 2 → X) :
    form₁ (coord.symm p) ((coord.symm : X → Y) ∘ w) = (1+p.2^2) * areaX w := by
  have hw : (coord : Y → X) ∘ ((coord.symm : X → Y) ∘ w) = w := by
    funext i
    exact coord.apply_symm_apply (w i)
  rw [form₁,ContinuousAlternatingMap.smul_apply,coord.apply_symm_apply]
  change (1+p.2^2) * areaX ((coord : Y → X) ∘ ((coord.symm : X → Y) ∘ w)) = _
  rw [hw]

private theorem form₁_smooth : ContDiff ℝ ∞ form₁ := by
  have hcoord : ContDiff ℝ ∞ (fun q : Y => (coord q).2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp (coord : Y →L[ℝ] X).contDiff
  exact (contDiff_const.add (hcoord.pow 2)).smul contDiff_const

private theorem model_mark_pair (y : ℝ) :
    (form₁ (y,(0:L))).compContinuousLinearMap (affineA y : X →L[ℝ] Y) = form₀ (y,0) := by
  ext w
  change form₁ (y,(0:L)) ((coord.symm : X → Y) ∘ w) = areaX w
  rw [← affineAtMark,form₁_on_image]
  change (1+(0:ℝ)^2)*areaX w = areaX w
  simp

private theorem dimX : Module.finrank ℝ X = 2 := by
  norm_num [Module.finrank_prod,Module.finrank_self]

private theorem closed_in_dim_two {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = 2) (B : V [⋀^Fin 3]→L[ℝ] ℝ) : B = 0 := by
  ext w
  have hw : ¬ LinearIndependent ℝ w := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [hd] at hh
    norm_num at hh
  exact B.toAlternatingMap.map_linearDependent w hw

private theorem form₀_nondegenerate (p : X) : markedTwoLeftNondegenerate (form₀ p) := by
  intro u hu
  have h₁ := hu ((0:ℝ),1)
  have h₂ := hu ((1:ℝ),0)
  rw [form₀,area_slots] at h₁ h₂
  apply Prod.ext
  · simpa using h₁
  · simpa using h₂

private def unitR (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] : Unit →* T ≃L[ℝ] T := 1
local notation "RX" => (splitLinearRepresentation (unitR ℝ) (unitR ℝ))
local notation "RY" => (splitLinearRepresentation (unitR ℝ) (unitR L))

private theorem source_phase (g : Unit) (p : X) : RX g p = p := by
  rw [splitLinearRepresentation_apply]
  rfl

private theorem target_phase (g : Unit) (p : Y) : RY g p = p := by
  rw [splitLinearRepresentation_apply]
  rfl

private theorem actual_cross_model_comparison :
    ∃ e : OpenPartialHomeomorph X Y,
      let δ := markedTwoDifference e form₀ form₁
      let α := markedRadialPrimitive δ
      let F := markedRelativeMoserVector form₀ δ α
      let Fb := markedRelativeMoserVector (markedReversePencilBase form₀ δ) (-δ) (-α)
      ∃ (r : ℝ) (Φ : OpenPartialHomeomorph X X) (d : OpenPartialHomeomorph X Y),
        (e : X → Y) = coord.symm ∧
        MarkedSignedTimeOneNativeSmooth RX F Fb (markedInvariantCurveEntry RX (0,0) r) (0,0) Φ ∧
        MarkedSmoothAffineSymplecticComparison RX RY affineA form₀ form₁ e Φ 0 d := by
  have hρ : Continuous (fun q : Unit × ℝ => unitR ℝ q.1 q.2) := continuous_snd
  have hA : ContDiff ℝ ∞ (fun _ : ℝ => coord.symm.toContinuousLinearMap) := contDiff_const
  have ht (y : ℝ) (_ : y ∈ (univ : Set ℝ)) (u : ℝ) : affineA y (u,0) = (u,0) :=
    affineAtMark u
  have hCov (g : Unit) (y : ℝ) (_ : y ∈ (univ : Set ℝ))
      (_ : unitR ℝ g y ∈ (univ : Set ℝ)) (w : X) :
      affineA (unitR ℝ g y) (RX g w) = RY g (affineA y w) := by
    simp only [source_phase,target_phase,affineA]
  have hInv₀ (g : Unit) (p : X) (_ : p ∈ (univ : Set X)) (u v : X) :
      form₀ (RX g p) ![RX g u,RX g v] = form₀ p ![u,v] := by
    simp only [source_phase]
  have hInv₁ (g : Unit) (q : Y) (_ : q ∈ (univ : Set Y)) (u v : Y) :
      form₁ (RY g q) ![RY g u,RY g v] = form₁ q ![u,v] := by
    simp only [target_phase]
  have dimY : Module.finrank ℝ Y = 2 := coord.toLinearEquiv.finrank_eq.trans dimX
  obtain ⟨e,r,_,_,Φ,d,he,_,_,H,Hd⟩ :=
    exists_constructed_marked_local_smooth_symplectic_comparison (unitR ℝ) (unitR ℝ) (unitR L)
      affineA (U := univ) isOpen_univ hA.contDiffOn ht hρ hρ hCov
      (x := 0) (mem_univ _) (fun _ => rfl)
      (O₀ := univ) (O₁ := univ) isOpen_univ isOpen_univ (mem_univ _) (mem_univ _)
      form₀ form₁ contDiffOn_const form₁_smooth.contDiffOn
      (fun p _ => closed_in_dim_two dimX (markedExteriorTwo form₀ p))
      (fun q _ => closed_in_dim_two dimY (markedExteriorTwo form₁ q))
      hInv₀ hInv₁ (fun y _ _ _ => model_mark_pair y)
      (fun y _ => form₀_nondegenerate (y,0))
  exact ⟨e,r,Φ,d,he.trans affineJet_eq_model,H,Hd⟩

-- Two definitionally distinct models, literal restriction/composition,
-- the actual smooth inverse and the genuine closed-form pullback.
example :
    ∃ (e : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X)
      (d : OpenPartialHomeomorph X Y),
      d = markedAffineEndpointComposition e Φ ∧ d.source = Φ.source ∧ d.target = e '' Φ.target ∧
      (0:X) ∈ d.source ∧ (0:Y) ∈ d.target ∧
      EqOn (markedTwoPullback d form₁) form₀ d.source ∧
      EqOn (markedTwoPullback d.symm form₀) form₁ d.target ∧
      (∀ p ∈ d.source, markedTwoLeftNondegenerate (form₀ p)) ∧
      (∀ q ∈ d.target, markedTwoLeftNondegenerate (form₁ q)) ∧
      ∃ ψ : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,Y) (markedComparisonSourceOpens d) (markedComparisonTargetOpens d) ∞,
        ψ.toEquiv = d.toHomeomorphSourceTarget.toEquiv ∧
        (∀ p : markedComparisonSourceOpens d, ((ψ p : markedComparisonTargetOpens d) : Y) = e (Φ p)) ∧
        (∀ q : markedComparisonTargetOpens d, ((ψ.symm q : markedComparisonSourceOpens d) : X) =
          Φ.symm (e.symm q)) := by
  obtain ⟨e,_,Φ,d,_,_,H⟩ := actual_cross_model_comparison
  obtain ⟨ψ,hEq,hF,hB⟩ := H.nativeOpenDiffeomorph
  let h := H.originalComparison
  exact ⟨e,Φ,d,H.sameComparison,h.source_eq,h.target_eq,h.centerSource,h.centerTarget,h.actualPullback,
    H.actualInversePullback,H.sourceNondegenerate,H.targetNondegenerate,
    ψ,hEq,fun p => (hF p).trans (congrFun h.forward_eq p),
    fun q => (hB q).trans (congrFun h.inverse_eq q)⟩

-- The actual comparison cannot agree with its bare affine seed
-- on the whole source: the target area's nonconstant coefficient
-- forces a real off-mark change, not an identity-flow vacuity.
example :
    ∃ (e d : OpenPartialHomeomorph X Y),
      ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target ∧
      EqOn (markedTwoPullback d form₁) form₀ d.source ∧
      HasFDerivAt d (coord.symm : X →L[ℝ] Y) 0 ∧
      ∃ p ∈ d.source, p.2 ≠ 0 ∧ d p ≠ e p := by
  obtain ⟨e,_,Φ,d,he,_,H⟩ := actual_cross_model_comparison
  let h := H.originalComparison
  have hj : HasFDerivAt d (coord.symm : X →L[ℝ] Y) 0 :=
    (h.markedForward 0 h.centerSource).2
  refine ⟨e,d,H.forwardSmooth,H.inverseSmooth,h.actualPullback,hj,?_⟩
  by_contra! same
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.1 d.open_source (0:X) h.centerSource
  let p : X := (0,ε/2)
  have hp : p ∈ d.source := hBall (by
    rw [Metric.mem_ball]
    change dist ((0:ℝ),ε/2) ((0:ℝ),0) < ε
    rw [dist_prod_same_left,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hO : IsOpen {q : X | q.2 ≠ 0} :=
    isOpen_compl_singleton.preimage continuous_snd
  have hpn : p.2 ≠ 0 := (half_pos hε).ne'
  have hnear : ∀ᶠ q : X in nhds p, q ∈ d.source ∧ q.2 ≠ 0 :=
    (d.open_source.inter hO).mem_nhds ⟨hp,hpn⟩
  have heq : (d : X → Y) =ᶠ[nhds p] (coord.symm : X → Y) :=
    hnear.mono fun q hq => (same q hq.1 hq.2).trans (congrFun he q)
  have hv : d p = coord.symm p := heq.eq_of_nhds
  have hd : fderiv ℝ d p = (coord.symm : X →L[ℝ] Y) :=
    heq.fderiv_eq.trans (coord.symm : X →L[ℝ] Y).hasFDerivAt.fderiv
  let w : Fin 2 → X := ![((1:ℝ),0),(0,1)]
  have hc := congrArg (fun B : ΩX => B w) (h.actualPullback hp)
  change form₁ (d p) ((fderiv ℝ d p : X → Y) ∘ w) = areaX w at hc
  rw [hv,hd] at hc
  change form₁ (coord.symm p) ((coord.symm : X → Y) ∘ w) = areaX w at hc
  rw [form₁_on_image,show areaX w = 1 from area_value,mul_one] at hc
  have hpos : 0 < p.2^2 := sq_pos_of_ne_zero hpn
  linarith

-- Both sides of the real terminal-time map are the literal chosen
-- forward/reversed trajectories on the old matching open subtypes.
example :
    ∃ e : OpenPartialHomeomorph X Y,
      let δ := markedTwoDifference e form₀ form₁
      let α := markedRadialPrimitive δ
      let F := markedRelativeMoserVector form₀ δ α
      let Fb := markedRelativeMoserVector (markedReversePencilBase form₀ δ) (-δ) (-α)
      ∃ (r : ℝ) (Φ : OpenPartialHomeomorph X X),
        let S := markedInvariantCurveEntry RX (0,0) r
        Φ.source = S ∩ markedPicardTimeOne F ⁻¹' S ∧
        Φ.target = S ∩ markedPicardTimeOne Fb ⁻¹' S ∧
        ∃ φ : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) (markedEndpointSourceOpens Φ) (markedEndpointTargetOpens Φ) ∞,
          φ.toEquiv = Φ.toHomeomorphSourceTarget.toEquiv ∧
          (∀ p : markedEndpointSourceOpens Φ,
            ((φ p : markedEndpointTargetOpens Φ) : X) = markedPicardLimit F p 1) ∧
          (∀ q : markedEndpointTargetOpens Φ,
            ((φ.symm q : markedEndpointSourceOpens Φ) : X) = markedPicardLimit Fb q 1) := by
  obtain ⟨e,r,Φ,_,_,H,_⟩ := actual_cross_model_comparison
  obtain ⟨φ,hEq,hF,hB⟩ := H.nativeOpenDiffeomorph
  let h := H.originalEndpoint.matching
  exact ⟨e,r,Φ,h.source_eq,h.target_eq,φ,hEq,
    fun p => (hF p).trans (congrFun h.forward_eq p),
    fun q => (hB q).trans (congrFun h.reverse_eq q)⟩

#print axioms markedOpenNativeSmoothDiffeomorph
#print axioms markedOpenNativeSmoothDiffeomorph_toEquiv
#print axioms markedOpenNativeSmoothDiffeomorph_forward
#print axioms markedOpenNativeSmoothDiffeomorph_reverse
#print axioms marked_affine_endpoint_smooth
#print axioms MarkedSignedTimeOneNativeC1.upgrade_to_native_smooth
#print axioms exists_actual_marked_signed_time_one_native_smooth_diffeomorph
#print axioms marked_smooth_comparison_inverse_form
#print axioms actual_marked_signed_same_window_smooth_comparison
#print axioms exists_constructed_marked_local_smooth_symplectic_comparison
end Cannas.ActualCoisotropicAffine
