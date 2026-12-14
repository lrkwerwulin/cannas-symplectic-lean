import CannasHarness.HW23ActualMomentOrdinaryOverlap
import CannasHarness.HW23ActualInvariantMetricMomentPrimitive
import CannasHarness.HW23ActualExcisionHalfspace

/-! The verified ordinary signed moment primitive transported into the
genuine ambient halfspace coordinate of the actual excised surface.
In particular the two-form coefficient at the boundary origin is an
ordinary derivative of an actual ambient extension, not a formal
within-halfspace coefficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold ContinuousLinearMap Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualMomentExcisionOverlap
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualExcisionHalfspace
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualChartMetricMomentPrimitive
open CannasHarness.Smooth.HW23ActualMomentOrdinaryOverlap
open CannasHarness.Smooth.HW23ActualRadianInvariantMetricTransport
open CannasHarness.Smooth.HW23ActualInvariantMetricMomentPrimitive

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "P" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ,P)
variable (p : M)
local notation "c" => extChartAt IE p

/-- In ambient coordinates H, evaluate the same native covector at the
actual inverse-chart tangent vector, scaled by the same negative μ. -/
def actualAmbientNegativeMomentCovector (H : OpenPartialHomeomorph M P)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (w : P) : P →L[ℝ] ℝ :=
  -(μ (H.symm w)) •
    (actualNativeNormalizedCovector G (H.symm w)).comp
      (show P →L[ℝ] E from mfderiv IP IE H.symm w)

private def toOrdinary (H : OpenPartialHomeomorph M P) (w : P) : E :=
  c (H.symm w)

/-- The true ambient-to-ordinary overlap reexpresses the actual
pullback covector, including the derivative of the ambient inverse. -/
theorem actualAmbientNegativeMomentCovector_pullback
    (H : OpenPartialHomeomorph M P) (hH : ContMDiffOn IP IE ∞ H.symm H.target)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ)
    (w : P) (hw : w ∈ H.target) (hp : H.symm w ∈ (c).source) :
    let T : P → E := toOrdinary p H
    let β := fun z : E => -(μ ((c).symm z)) • actualRadianChartNormalizedCovector p G z
    ContDiffAt ℝ ∞ T w ∧ (T w) ∈ (c).target ∧ (c).symm (T w) = H.symm w ∧
      actualAmbientNegativeMomentCovector H G μ w = (β (T w)).comp (fderiv ℝ T w) := by
  let T : P → E := toOrdinary p H
  have hInv : ContMDiffAt IP IE ∞ H.symm w :=
    (hH w hw).contMDiffAt (H.open_target.mem_nhds hw)
  have hRead : ContMDiffAt IE IE ∞ c (H.symm w) := by
    apply contMDiffAt_extChartAt'
    rwa [← extChartAt_source (I := IE)]
  have hT : ContMDiffAt IP IE ∞ T w := hRead.comp w hInv
  have hY : T w ∈ (c).target := (c).map_source hp
  have hSame : (c).symm (T w) = H.symm w := (c).left_inv hp
  have hInvD : (ordinaryChartInverseD p (T w)).comp
      (show E →L[ℝ] E from mfderiv IE IE c (H.symm w)) = ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := IE) hY
    rw [modelWithCornersSelf_coe,range_id,mfderivWithin_univ,hSame] at h
    exact h
  have hChain : fderiv ℝ T w =
      (show E →L[ℝ] E from mfderiv IE IE c (H.symm w)).comp
        (show P →L[ℝ] E from mfderiv IP IE H.symm w) := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv IP IE ((⇑(c)) ∘ ⇑H.symm) w = _
    exact mfderiv_comp w (hRead.mdifferentiableAt (by simp)) (hInv.mdifferentiableAt (by simp))
  have hChange : (ordinaryChartInverseD p (T w)).comp (fderiv ℝ T w) =
      (show P →L[ℝ] E from mfderiv IP IE H.symm w) := by
    rw [hChain,← ContinuousLinearMap.comp_assoc,hInvD,ContinuousLinearMap.id_comp]
  refine ⟨hT.contDiffAt,hY,hSame,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change -(μ (H.symm w)) * actualNativeNormalizedCovector G (H.symm w)
      ((mfderiv IP IE H.symm w) v) =
    -(μ ((c).symm (T w))) * actualRadianChartNormalizedCovector p G (T w) (fderiv ℝ T w v)
  rw [actualRadianChartNormalizedCovector_is_pullback p hA G _ _ hY,hSame]
  have hd := congrArg (fun L : P →L[ℝ] E => L v) hChange
  change ordinaryChartInverseD p (T w) (fderiv ℝ T w v) = (mfderiv IP IE H.symm w) v at hd
  rw [hd]

/-- At the genuine open ambient halfspace chart, the same −μθ has
signed ordinary derivative equal to the pullback of the Hamiltonian
two-form coefficient, up to and including the actual face. -/
theorem actualAmbientNegativeMomentCovector_signedDerivative
    (e : E ≃ₗᵢ[ℝ] ℂ) (H : OpenPartialHomeomorph M P)
    (hH : ContMDiffOn IP IE ∞ H.symm H.target)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (hInv : ActualRadianMetricInvariant G)
    (μ : M → ℝ) (w : P) (hw : w ∈ H.target) (hp : H.symm w ∈ (c).source)
    (hMove : actualNativeRadianField (E := E) (H.symm w) ≠ 0)
    (hPos : ∀ v : E, v ≠ 0 → 0 < G (H.symm w) v v)
    (hMetric : DifferentiableAt ℝ (ordinaryChartMetric p G) (toOrdinary p H w))
    (hMu : DifferentiableAt ℝ (fun z => μ ((c).symm z)) (toOrdinary p H w))
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) (hSkew : ∀ u v : E, Ω u v = -Ω v u)
    (hHam : ∀ v : E, fderiv ℝ (fun z => μ ((c).symm z)) (toOrdinary p H w) v =
      Ω (actualRadianChartField p (toOrdinary p H w)) v)
    (u v : P) :
    fderiv ℝ (actualAmbientNegativeMomentCovector H G μ) w u v -
      fderiv ℝ (actualAmbientNegativeMomentCovector H G μ) w v u =
        Ω (fderiv ℝ (toOrdinary p H) w u) (fderiv ℝ (toOrdinary p H) w v) := by
  let T : P → E := toOrdinary p H
  let β := fun y : E => -(μ ((c).symm y)) • actualRadianChartNormalizedCovector p G y
  obtain ⟨hT,hY,hSame,_⟩ := actualAmbientNegativeMomentCovector_pullback p H hH hA G μ w hw hp
  have hLoc : actualAmbientNegativeMomentCovector H G μ =ᶠ[𝓝 w]
      (fun z => (β (T z)).comp (fderiv ℝ T z)) := by
    have hSrc : ∀ᶠ z in 𝓝 w, H.symm z ∈ (c).source :=
      (H.continuousAt_symm hw).eventually ((isOpen_extChartAt_source p).mem_nhds hp)
    filter_upwards [H.open_target.mem_nhds hw,hSrc] with z hz hz'
    exact (actualAmbientNegativeMomentCovector_pullback p H hH hA G μ z hz hz').2.2.2
  have hM : actualNativeRadianField (E := E) ((c).symm (T w)) ≠ 0 := by rwa [hSame]
  have hP : ∀ v : E, v ≠ 0 → 0 < G ((c).symm (T w)) v v := by rwa [hSame]
  have hβ : DifferentiableAt ℝ β (T w) :=
    actualChartMinusMomentPrimitive_differentiableAt p hA G μ (T w) hY hM hP hMetric hMu
  have hΩ := actualChartMinusMomentPrimitive_signedDerivative_of_invariant_metric
    p e hA G hInv μ (T w) hY hM hP hMetric hMu Ω hSkew hHam
  rw [hLoc.fderiv_eq]
  exact (ordinarySignedCovectorDerivative_pullback T β w (hT.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) hβ u v).trans
    (hΩ (fderiv ℝ T w u) (fderiv ℝ T w v))

variable [ProperSpace E] [T2Space M]

/-- One radius bound works on the actual finite fixed-point excision.
At each inner circle point one can take its verified ambient flattened
chart, with true excised side, and the exact independently measured
primitive has the signed pullback derivative at its actual origin.
No integration theorem is included. -/
theorem actualExcision_boundaryOrigin_momentPrimitive
    (hF : (actualSurfaceFixedSet M).Finite)
    (e : E ≃ₗᵢ[ℝ] ℂ) (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (hInv : ActualRadianMetricInvariant G)
    (μ : M → ℝ) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
    ∀ p ∈ actualSurfaceFixedSet M, ∀ t : ℝ,
      let x := actualClockwiseNativeCircle p e r t
      let y := ordinaryFixedPointChartCircle p e r (-t)
      ∃ H : OpenPartialHomeomorph M P,
        x ∈ H.source ∧ H x = (0,0) ∧
        (∀ z ∈ H.source, z ∈ (actualFiniteFixedExcision (E := E) r : Set M) ↔ 0 ≤ (H z).1) ∧
        (∀ Ω : E →L[ℝ] E →L[ℝ] ℝ,
          actualNativeRadianField (E := E) x ≠ 0 →
          (∀ v : E, v ≠ 0 → 0 < G x v v) →
          DifferentiableAt ℝ (ordinaryChartMetric p G) y →
          DifferentiableAt ℝ (fun z => μ ((extChartAt IE p).symm z)) y →
          (∀ u v : E, Ω u v = -Ω v u) →
          (∀ v : E, fderiv ℝ (fun z => μ ((extChartAt IE p).symm z)) y v =
            Ω (actualRadianChartField p y) v) →
          ∀ u v : P,
            let A := actualAmbientNegativeMomentCovector H G μ
            let T := fun z : P => extChartAt IE p (H.symm z)
            fderiv ℝ A (0,0) u v - fderiv ℝ A (0,0) v u =
              Ω (fderiv ℝ T (0,0) u) (fderiv ℝ T (0,0) v)) := by
  obtain ⟨R₁,hR₁,hCharts⟩ := actualExcision_localHalfspace hF e
  obtain ⟨R₂,hR₂,hDisks⟩ := actualFiniteFixedDisks_commonRadius (E := E) hF
  refine ⟨min R₁ R₂,lt_min hR₁ hR₂,?_⟩
  intro r hr hrr p hp t
  obtain ⟨H,hx,h0,_,hInvH,_,hSide⟩ := hCharts r hr (hrr.trans_le (min_le_left _ _)) p hp t
  let x := actualClockwiseNativeCircle p e r t
  let y := ordinaryFixedPointChartCircle p e r (-t)
  have hyBall : y ∈ closedBall (extChartAt IE p p) r := by
    apply mem_closedBall.mpr
    change dist (extChartAt IE p p + r • e.symm (ordinaryUnitClock (-t))) (extChartAt IE p p) ≤ r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      e.symm.norm_map,ordinaryUnitClock_norm,mul_one]
  have hy : y ∈ (extChartAt IE p).target :=
    ((hDisks r hr (hrr.le.trans (min_le_right _ _))).2 p hp).1 hyBall
  have hBack : H.symm (0,0) = x := by
    rw [← h0]
    exact H.left_inv hx
  have hHit : toOrdinary p H (0,0) = y := by
    change extChartAt IE p (H.symm (0,0)) = y
    rw [hBack]
    exact (extChartAt IE p).right_inv hy
  have hTar : (0,0) ∈ H.target := by
    rw [← h0]
    exact H.map_source hx
  have hSrc : H.symm (0,0) ∈ (extChartAt IE p).source := by
    rw [hBack]
    exact (extChartAt IE p).map_target hy
  refine ⟨H,hx,h0,(fun z hz => (hSide z hz).2.2),?_⟩
  intro Ω hMove hPos hMetric hMu hSkew hHam u v
  exact actualAmbientNegativeMomentCovector_signedDerivative p e H hInvH hA G hInv μ
    (0,0) hTar hSrc (by rwa [hBack]) (by rwa [hBack]) (by rwa [hHit]) (by rwa [hHit])
    Ω hSkew (by rwa [hHit]) u v

#print axioms actualAmbientNegativeMomentCovector_pullback
#print axioms actualAmbientNegativeMomentCovector_signedDerivative
#print axioms actualExcision_boundaryOrigin_momentPrimitive
end CannasHarness.Smooth.HW23ActualMomentExcisionOverlap
