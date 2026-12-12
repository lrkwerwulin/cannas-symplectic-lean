import CannasHarness.Chapter08RelativeFrameCovariance
import CannasHarness.Chapter09CotangentCoordinateConstructor
import CannasHarness.Chapter08SmoothPrescribedNormalMap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08NativeRelativeLinear
open Ch13RawTwoFormPairing Ch09NativeNormalFiber Ch09NormalBundleMaps
open Ch09NormalChartMetric Ch09NormalChartData Ch09NormalLiftCharts Ch09NormalNativeSolver
open Ch09NormalCoordinateSolver Ch08RelativeSymplecticFrames Ch08RelativeFrameCovariance
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local instance dualNorm : NormedAddCommGroup (StrongDual ℝ F) := inferInstance
local instance dualSpace : NormedSpace ℝ (StrongDual ℝ F) := inferInstance
local instance bidualNorm : NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ F)) := inferInstance
local instance bidualSpace : NormedSpace ℝ (StrongDual ℝ (StrongDual ℝ F)) := inferInstance

def nativeD (S : ClosedSubmanifold F N E M) (p : N) : F→L[ℝ]E :=
  mfderiv IF IE S.inclusion p

def normalLift (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) :
    StrongDual ℝ F→L[ℝ]E := by
  letI : FiniteDimensional ℝ (CotangentFiber F N p) := by
    change FiniteDimensional ℝ (F→L[ℝ]ℝ)
    infer_instance
  exact (orthogonalNormalFiber S g p).subtypeL.comp
    (show StrongDual ℝ F→L[ℝ]orthogonalNormalFiber S g p from
      (normalCotangent S g w hLag p).symm.toContinuousLinearEquiv.toContinuousLinearMap)

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem native_isotropic (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) (u v : F) :
    asBilinear (E := E) (w.form (S.inclusion p)) (nativeD S p u) (nativeD S p v)=0 :=
  (tangentImage_lagrangian S w hLag p).isIsotropic
    (show nativeD S p u∈tangentImage S p from ⟨u,rfl⟩) _
    (show nativeD S p v∈tangentImage S p from ⟨v,rfl⟩)

omit [T2Space M] in
theorem normalLift_pair (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (p : N) (ξ : StrongDual ℝ F) (u : F) :
    asBilinear (E := E) (w.form (S.inclusion p)) (normalLift S g w hLag p ξ) (nativeD S p u)=ξ u := by
  rw [asBilinear_apply]
  exact normalCotangent_inverse_pairing S g w hLag p ξ u

def nativeFrame (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) :
    (F×StrongDual ℝ F)≃L[ℝ]E :=
  frameEquiv (nativeD S p) (show TwoForm E from w.form (S.inclusion p)) (normalLift S g w hLag p)
    (S.closedEmbedding.1.2 p) (native_isotropic S w hLag p) (normalLift_pair S g w hLag p) hLag.2.symm

omit [T2Space M] in
theorem nativeFrame_base (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) (u : F) :
    nativeFrame S g w hLag p (u,0)=nativeD S p u :=
  frameEquiv_base _ _ _ _ _ _ _ u

omit [T2Space M] in
theorem nativeFrame_pair (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (p : N) (z z' : F×StrongDual ℝ F) :
    asBilinear (E := E) (w.form (S.inclusion p))
      (nativeFrame S g w hLag p z) (nativeFrame S g w hLag p z')=z.2 z'.1-z'.2 z.1 :=
  frame_pair _ _ _ (native_isotropic S w hLag p) (normalLift_pair S g w hLag p) z z'

/-- Actual pointwise relative symplectic first jet, built from the two
genuine canonical corrected native normal frames. -/
def relative (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) (p : N) : E≃L[ℝ]E :=
  (nativeFrame S g w₀ h₀ p).symm.trans (nativeFrame S g w₁ h₁ p)

omit [T2Space M] in
theorem relative_fixes_tangent (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) (p : N) (u : F) :
    relative S g w₀ w₁ h₀ h₁ p (nativeD S p u)=nativeD S p u := by
  have hInv : (nativeFrame S g w₀ h₀ p).symm (nativeD S p u)=(u,0) := by
    rw [←nativeFrame_base S g w₀ h₀ p u]
    exact (nativeFrame S g w₀ h₀ p).symm_apply_apply (u,0)
  change nativeFrame S g w₁ h₁ p ((nativeFrame S g w₀ h₀ p).symm (nativeD S p u))=nativeD S p u
  rw [hInv]
  exact nativeFrame_base S g w₁ h₁ p u

omit [T2Space M] in
theorem relative_preserves (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S)
    (p : N) (u v : E) :
    Form.eval₂ w₁.form (S.inclusion p) (relative S g w₀ w₁ h₀ h₁ p u)
      (relative S g w₀ w₁ h₀ h₁ p v)=Form.eval₂ w₀.form (S.inclusion p) u v := by
  let z:=(nativeFrame S g w₀ h₀ p).symm u
  let z':=(nativeFrame S g w₀ h₀ p).symm v
  have hA:=nativeFrame_pair S g w₀ h₀ p z z'
  have hB:=nativeFrame_pair S g w₁ h₁ p z z'
  have h:=hB.trans hA.symm
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply] at h
  rw [asBilinear_apply,asBilinear_apply] at h
  exact h

def chartFrameMap (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (p q : N) : (F×StrongDual ℝ F)→L[ℝ]E :=
  frameMap (D S p q) (W S w p q) (lift (G S g p q) (W S w p q) (D S p q))

omit [T2Space M] in
theorem normalLift_frame (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (p q : N) (hq : q∈patch S p) :
    frameB (frameE S p q hq) (frameF S p q hq) (normalLift S g w hLag q)=
      lift (G S g p q) (W S w p q) (D S p q) := by
  apply ContinuousLinearMap.ext
  intro ξ
  let z:=Ch09CotangentCoordinateConstructor.ofChart p q ξ
  have hz : z.proj∈patch S p := hq
  have h:=inverse_frame_formula S g w hLag p z hz
  rw [Ch09CotangentCoordinateConstructor.covectorChart_ofChart p q hq.1 ξ] at h
  have hξ : z.snd=dualBack (frameF S p q hq) ξ := by
    ext u
    rfl
  change (frameE S p q hq).symm (normalLift S g w hLag q z.snd)=_ at h
  rw [hξ] at h
  exact h

omit [T2Space M] in
theorem nativeFrame_covariance (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (p q : N) (hq : q∈patch S p) (z : F×StrongDual ℝ F) :
    frameE S p q hq (chartFrameMap S g w p q z)=
      nativeFrame S g w hLag q (parameterChange (frameF S p q hq) z) := by
  change frameE S p q hq
    (frameMap (D S p q) (W S w p q) (lift (G S g p q) (W S w p q) (D S p q)) z)=_
  rw [←normalLift_frame S g w hLag p q hq,D_frame S p q hq,W_frame S w p q hq]
  exact frameMap_covariance _ _ _ _ _ z

omit [T2Space M] in
theorem chartFrameMap_invertible (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (p q : N) (hq : q∈patch S p) : (chartFrameMap S g w p q).IsInvertible := by
  let e:=frameE S p q hq
  let A:=((parameterChange (frameF S p q hq)).trans (nativeFrame S g w hLag q)).trans e.symm
  refine ⟨A,?_⟩
  apply ContinuousLinearMap.ext
  intro z
  apply e.injective
  change e (e.symm (nativeFrame S g w hLag q (parameterChange (frameF S p q hq) z)))=
    e (chartFrameMap S g w p q z)
  rw [e.apply_symm_apply]
  exact (nativeFrame_covariance S g w hLag p q hq z).symm

theorem chartFrameMap_smoothAt_center (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) :
    ContMDiffAt IF 𝓘(ℝ,(F×StrongDual ℝ F)→L[ℝ]E) ∞ (chartFrameMap S g w p) p :=
  frameMap_contMDiffAt (D_smoothAt_center S p) (W_smoothAt_center S w p)
    (actual_lift_smoothAt S g w hLag p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem coefficients_frame (S : ClosedSubmanifold F N E M) (L : N→(E≃L[ℝ]E))
    (p q : N) (hq : q∈patch S p) :
    Ch08SmoothPrescribedNormalMap.coefficients S L (S.inclusion p) q=
      (frameE S p q hq).symm.toContinuousLinearMap.comp
        ((L q).toContinuousLinearMap.comp (frameE S p q hq).toContinuousLinearMap) := by
  rfl

omit [T2Space M] in
/-- Actual native centered chart representative of L, with the original
ambient first jet rather than an abstract matrix being identified. -/
theorem relative_coefficients (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S)
    (p q : N) (hq : q∈patch S p) :
    Ch08SmoothPrescribedNormalMap.coefficients S (relative S g w₀ w₁ h₀ h₁) (S.inclusion p) q=
      (chartFrameMap S g w₁ p q).comp (chartFrameMap S g w₀ p q).inverse := by
  rw [coefficients_frame S _ p q hq]
  exact relative_matrix_covariance _ _ _ _ (chartFrameMap_invertible S g w₀ h₀ p q hq)
    (frameE S p q hq) (parameterChange (frameF S p q hq))
    (nativeFrame_covariance S g w₀ h₀ p q hq) (nativeFrame_covariance S g w₁ h₁ p q hq)

/-- True smoothness of the original first jet in its actual centered
ambient chart, derived from proved inverse-map smoothness and the exact
normal solver. No smooth symplectic linear family is supplied. -/
theorem relative_centered_smooth (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) (p : N) :
    ContMDiffAt IF 𝓘(ℝ,E→L[ℝ]E) ∞
      (Ch08SmoothPrescribedNormalMap.coefficients S (relative S g w₀ w₁ h₀ h₁) (S.inclusion p)) p := by
  letI : CompleteSpace (F×StrongDual ℝ F) := FiniteDimensional.complete ℝ _
  have hA₀:=chartFrameMap_smoothAt_center S g w₀ h₀ p
  have hA₁:=chartFrameMap_smoothAt_center S g w₁ h₁ p
  have hInv:=((chartFrameMap_invertible S g w₀ h₀ p p (patch_center S p)).contDiffAt_map_inverse
    (n := ∞)).contMDiffAt.comp p hA₀
  apply (hA₁.clm_comp hInv).congr_of_eventuallyEq
  filter_upwards [(patch_open S p).mem_nhds (patch_center S p)] with q hq
  exact relative_coefficients S g w₀ w₁ h₀ h₁ p q hq

#print axioms native_isotropic
#print axioms normalLift_pair
#print axioms nativeFrame_base
#print axioms nativeFrame_pair
#print axioms relative_fixes_tangent
#print axioms relative_preserves
#print axioms normalLift_frame
#print axioms nativeFrame_covariance
#print axioms chartFrameMap_invertible
#print axioms chartFrameMap_smoothAt_center
#print axioms coefficients_frame
#print axioms relative_coefficients
#print axioms relative_centered_smooth
end CannasHarness.Smooth.Ch08NativeRelativeLinear
