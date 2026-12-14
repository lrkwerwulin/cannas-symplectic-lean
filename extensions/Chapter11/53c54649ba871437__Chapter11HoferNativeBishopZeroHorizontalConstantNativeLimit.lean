import CannasHarness.Chapter11HoferNativeBishopZeroOriginDecayZeroOpenLeft
import CannasHarness.Chapter11HoferNativeRealPlanarStrongMinimum
import CannasHarness.Chapter11HoferNativeRealBoundaryReflectionClosedHalf

/-! If the actual strict-left horizontal density is zero and one
actual interior height reaches the ceiling, the true original
limit is constant. The proof uses the resident real planar
log comparison, same native signed CR and the observed map.
No derivative or chart is assumed on the limiting seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 27500000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "left" => nativeHoferCROpenLeft
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_zero_horizontal_and_true_interior_ceiling_force_same_closed_left_constant
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hH : ∀ z∈left,nativeHalfHorizontalDensity α X (fun p v=>J p v) L.v z=0)
    (x : P) (hx : x∈left) (hCeil : (L.g x).1=A) :
    let a := fun z=>(L.g z).1
    (∀ z∈nativeBishopClosedCayleyLeft,L.g z=(A,j (L.v 0)) ∧ L.v z=L.v 0) ∧
    (∀ z∈left,fderiv ℝ L.g z=0 ∧ fderiv ℝ a z=0 ∧ mfderiv IP IE L.v z=0) ∧
    ∀ φ : AdmissibleHoferCutoff,
      (∫⁻ z in left,ENNReal.ofReal (actualHoferDensity α L.v a φ.toFun z) ∂volume)=0 := by
  let a := fun z=>(L.g z).1
  let w := fun z=>A-a z
  let hU := native_hofer_CR_open_left_isOpen
  obtain ⟨hg,hu,hCR⟩ := L.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  have hv : ContMDiffOn IP IE ∞ L.v left := contMDiff_snd.comp_contMDiffOn hu
  have ha : ContDiffOn ℝ ∞ a left := contDiff_fst.comp_contDiffOn hg
  have hw : ContDiffOn ℝ ∞ w left := contDiffOn_const.sub ha
  have hTop (z : P) (hz : z∈left) : a z≤A :=
    L.actual_bounded_Cayley_same_original_height_le_fixed_seam hr hα hX hStrict z (show z.1<0 from hz).le
  have hN (z : P) (hz : z∈left) : 0≤w z := sub_nonneg.mpr (hTop z hz)
  have hLap (z : P) (hz : z∈left) : nativeCylinderLaplacian w z≤0 := by
    have hEq : w=(fun y=>(-1:ℝ)*a y+0*a y+A) := funext fun y=>by dsimp only [w]; ring
    rw [hEq,native_hofer_actual_laplacian_linear a a _ _ _ hU ha ha z hz,
      native_hofer_true_open_cylindrical_CR_height_laplacian α hα X hX J L.v a hU hv ha hCR z hz,
      hH z hz]
    norm_num
  have hConv : Convex ℝ left :=
    (convex_Iio (𝕜:=ℝ) (0:ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have hA (z : P) (hz : z∈left) : a z=A := by
    have hZero : w x=0 := sub_eq_zero.mpr hCeil.symm
    exact (sub_eq_zero.mp (native_hofer_nonnegative_planar_superharmonic_interior_zero_is_constant
      w hU hConv.isPreconnected hw hN hLap x hx hZero z hz)).symm
  have hJet (z : P) (hz : z∈left) : fderiv ℝ a z=0 ∧ mfderiv IP IE L.v z=0 := by
    by_contra hBoth
    have h := native_bishop_true_CR_nonzero_jet_strict_height_below_actual_ceiling
      α hα X hX J L.v a hU hv ha hCR hStrict A z hz hTop hBoth
    rw [hA z hz,sub_self] at h
    exact (lt_irrefl _) h
  have hGJet (z : P) (hz : z∈left) : fderiv ℝ L.g z=0 := by
    have hu' := ((hv z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
    have ha' := ((ha z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hj' := hj.mdifferentiableAt (x:=L.v z) (by simp)
    have h := native_bishop_affine_observed_hasFDerivAt j L.v a z hj' hu' ha'
    have hEq : (fun y=>(a y,j (L.v y)))=L.g := funext fun y=>Prod.ext rfl (L.common_original_projection y)
    rw [hEq] at h
    have hf := h.fderiv
    rw [(hJet z hz).1,(hJet z hz).2,ContinuousLinearMap.comp_zero] at hf
    exact hf.trans (by apply ContinuousLinearMap.ext; intro y; rfl)
  have hGLeft (z : P) (hz : z∈left) : L.g z=L.g x :=
    hConv.is_const_of_fderivWithin_eq_zero (hg.differentiableOn (by simp))
      (fun y hy=>by rw [fderivWithin_of_isOpen hU hy,hGJet y hy]) hz hx
  have hGc : IsClosed {z : P | L.g z=L.g x} :=
    isClosed_eq L.observed_limit_Lipschitz.continuous continuous_const
  have hGClosed (z : P) (hz : z∈nativeBishopClosedCayleyLeft) : L.g z=L.g x :=
    (closure_minimal hGLeft hGc) (native_hofer_CR_closure_open_left.symm ▸ hz)
  have hGZero : L.g 0=(A,j (L.v 0)) := Prod.ext (L.same_seam 0 rfl).1 (L.common_original_projection 0).symm
  refine ⟨?_,fun z hz=>⟨hGJet z hz,hJet z hz⟩,?_⟩
  · intro z hz
    have hEq : L.g z=L.g 0 := (hGClosed z hz).trans (hGClosed 0 (show (0:ℝ)≤0 from le_rfl)).symm
    refine ⟨hEq.trans hGZero,hEmb.injective ?_⟩
    rw [L.common_original_projection z,L.common_original_projection 0,hEq]
  · intro φ
    have hZ (z : P) (hz : z∈left) : actualHoferDensity α L.v a φ.toFun z=0 := by
      have ha' := ((ha z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have h := actual_hofer_density_identity α hα X hX (J (L.v z)) L.v hU hv a φ.toFun z hz
        ha' (φ.smooth.contDiffAt.differentiableAt (by simp)) (hCR z hz)
      change actualHoferDensity α L.v a φ.toFun z=
        deriv φ.toFun (a z)*((fderiv ℝ a z domainS)^2+(fderiv ℝ a z domainT)^2)+
          φ.toFun (a z)*nativeHalfHorizontalDensity α X (fun p v=>J p v) L.v z at h
      rw [h,(hJet z hz).1,hH z hz]
      simp
    rw [setLIntegral_congr_fun hU.measurableSet
      (show EqOn (fun z=>ENNReal.ofReal (actualHoferDensity α L.v a φ.toFun z)) (fun _=>0) left
        from fun z hz=>(congrArg ENNReal.ofReal (hZ z hz)).trans ENNReal.ofReal_zero),lintegral_zero]

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_zero_horizontal_and_true_interior_ceiling_force_same_closed_left_constant
end CannasHarness.Smooth.Ch11HoferNativeBubble
