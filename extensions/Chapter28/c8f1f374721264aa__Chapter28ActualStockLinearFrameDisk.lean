import CannasHarness.Chapter28ActualNativeCenteredInverseJet
import CannasHarness.Chapter28ActualOriginalStockAmbientBochner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockLinearFrameDisk
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualOriginalStockAmbientBochner
open CannasHarness.Chapter28ActualNativeCenteredInverseJet

variable {K E F M:Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (K→Circle)
local notation "D" => CircleProductModel K
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iꜰ" => 𝓘(ℝ,F)
local instance actualStockAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

def actualStockFrameOpenBall (F:Type) [NormedAddCommGroup F] (r:ℝ) : Opens F :=
  ⟨ball 0 r,isOpen_ball⟩

def actualStockFrameOpenBall_zero (F:Type) [NormedAddCommGroup F] (r:ℝ) (hr:0<r) :
    actualStockFrameOpenBall F r :=
  ⟨0,mem_ball_self hr⟩

def actualStockFrameOpenBall_rotate (R:T→F≃L[ℝ]F) (hR:∀g:T,∀v:F,‖R g v‖=‖v‖)
    (r:ℝ) (g:T) (x:actualStockFrameOpenBall F r) : actualStockFrameOpenBall F r := by
  refine ⟨R g (x:F),?_⟩
  change dist (R g (x:F)) 0<r
  have hx : dist (x:F) 0<r := x.property
  rwa [dist_zero_right,hR,←dist_zero_right] 

variable [CompleteSpace E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Once an actual marked *linear* transverse embedding is given,
the nonlinear original equivariant transverse disk is no longer
an additional input. The real chart inverse constructs it on a
uniform invariant centered ball, with exactly the given native jet
and genuine injectivity. Construction of the marked linear frame
and orbit-complementary range is a separate issue. -/
theorem exists_actualOriginalStockDisk_from_linearFrame
    (ψ:SmoothAction D T E M) (p:M) (hp:∀g:T,ψ.action g p=p)
    (R:T→F≃L[ℝ]F) (hR:∀g:T,∀v:F,‖R g v‖=‖v‖)
    (L:F→L[ℝ]E) (hL:Injective L)
    (hInt:∀g:T,∀v:F,L (R g v)=actualStockOriginalTangentEquiv ψ p hp g (L v)) :
    ∃ (r:ℝ)(hr:0<r)(s:actualStockFrameOpenBall F r→M),
      ContMDiff Iꜰ Iₘ ∞ s ∧ Injective s ∧ s (actualStockFrameOpenBall_zero F r hr)=p ∧
      HasMFDerivAt Iꜰ Iₘ s (actualStockFrameOpenBall_zero F r hr) L ∧
      ∀ (g:T)(x:actualStockFrameOpenBall F r),
        s (actualStockFrameOpenBall_rotate R hR r g x)=ψ.action g (s x) := by
  obtain ⟨C,hpC,hC0,hD,hInv⟩ := exists_actualOriginalStockAmbientBochnerChart ψ p hp
  have h0T : (0:E)∈C.target := hC0 ▸ C.map_source hpC
  have hP : IsOpen (L ⁻¹' C.target) := C.open_target.preimage L.continuous
  have h0P : (0:F)∈L ⁻¹' C.target := by
    change L 0∈C.target
    rwa [map_zero]
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hP 0 h0P
  let U := actualStockFrameOpenBall F r
  let z := actualStockFrameOpenBall_zero F r hr
  let s : U→M := (C.symm : E→M) ∘ (L : F→E) ∘ (Subtype.val : U→F)
  have h𝓣 (x:U) : L x.val∈C.target := hBall x.property
  have hJetInv : HasMFDerivAt Iₘ Iₘ C.symm (0:E) (ContinuousLinearMap.id ℝ E) := by
    have h := actualNativeCenteredPartialInverse_hasMFDerivAt C hpC hD
    rwa [hC0] at h
  have hS : ContMDiff Iꜰ Iₘ ∞ s :=
    C.contMDiffOn_invFun.comp_contMDiff (L.contDiff.contMDiff.comp contMDiff_subtype_val) h𝓣
  have hCenter : s z=p := by
    change C.symm (L 0)=p
    rw [map_zero,←hC0]
    exact C.left_inv hpC
  have hJ : HasMFDerivAt Iꜰ Iₘ s z L := by
    have hLin : HasMFDerivAt Iꜰ Iₘ L z.val L := L.hasFDerivAt.hasMFDerivAt
    have hIn := hLin.comp z (actualNativeOpenVectorSubtype_hasMFDerivAt U z)
    have hIn' : HasMFDerivAt Iꜰ Iₘ ((L : F→E) ∘ (Subtype.val:U→F)) z L :=
      hIn.congr_mfderiv (by
        change L.comp (ContinuousLinearMap.id ℝ F)=L
        exact ContinuousLinearMap.comp_id L)
    have hT : HasMFDerivAt Iₘ Iₘ C.symm (((L : F→E) ∘ (Subtype.val:U→F)) z) (ContinuousLinearMap.id ℝ E) := by
      change HasMFDerivAt Iₘ Iₘ C.symm (L 0) (ContinuousLinearMap.id ℝ E)
      rwa [map_zero]
    exact (hT.comp z hIn').congr_mfderiv (by
      change (ContinuousLinearMap.id ℝ E).comp L=L
      exact ContinuousLinearMap.id_comp L)
  have hRead (x:U) : C (s x)=L x.val := C.right_inv (h𝓣 x)
  have hsInj : Injective s := by
    intro x y h
    exact Subtype.ext (hL ((hRead x).symm.trans ((congrArg (C:M→E) h).trans (hRead y))))
  refine ⟨r,hr,s,hS,hsInj,hCenter,hJ,?_⟩
  intro g x
  have hs : s x∈C.source := C.map_target (h𝓣 x)
  obtain ⟨hψ,hE⟩ := hInv (s x) hs g
  have hRot : C (s (actualStockFrameOpenBall_rotate R hR r g x))=C (ψ.action g (s x)) := by
    rw [hRead,hE,hRead]
    exact hInt g x.val
  calc
    s (actualStockFrameOpenBall_rotate R hR r g x)=
        C.symm (C (s (actualStockFrameOpenBall_rotate R hR r g x))) :=
      (C.left_inv (C.map_target (h𝓣 (actualStockFrameOpenBall_rotate R hR r g x)))).symm
    _=C.symm (C (ψ.action g (s x))) := congrArg (C.symm:E→M) hRot
    _=ψ.action g (s x) := C.left_inv hψ

#print axioms exists_actualOriginalStockDisk_from_linearFrame
end CannasHarness.Chapter28ActualStockLinearFrameDisk
