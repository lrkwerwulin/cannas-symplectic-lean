import CannasHarness.Chapter11HoferNativeBishopSameWholePlaneNativeSmooth
import CannasHarness.Chapter11HoferNativeBishopFarC1HoferEnergyCap
import CannasHarness.Chapter11HoferNativeBishopGivenFarC0WholePlaneC1
import CannasHarness.Chapter11HoferNativeIntrinsicTargetEnergy

/-! Whole-plane native smoothness of the same fixed original
far-affine limit, its actual nonconstancy and its true finite
smooth source and intrinsic target Hofer energies. No new chart
family, change of sequence, or existence of the given Bishop
family is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1240000
noncomputable section
open Set Filter Metric Function Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "Y" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,P)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

omit [FiniteDimensional ℝ E] in
theorem NativeBishopActualWholePlaneC1.actual_lift_nonconstant_of_center_derivative
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→Y} {v : P→M}
    (h : NativeBishopActualWholePlaneC1 j u a U g v α X J)
    (hD : (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖) :
    ∃ z : P,((g z).1,v z)≠((g 0).1,v 0) := by
  by_contra hn
  have hEq (z : P) : ((g z).1,v z)=((g 0).1,v 0) :=
    not_not.mp (fun hne=>hn ⟨z,hne⟩)
  have hConst : g=fun _=>g 0 := by
    funext z
    exact Prod.ext (congrArg (fun q : ℝ×M=>q.1) (hEq z))
      ((h.actual_observation z).symm.trans
        ((congrArg j (congrArg Prod.snd (hEq z))).trans (h.actual_observation 0)))
  rw [hConst] at hD
  norm_num at hD

theorem actual_native_bishop_same_fixed_far_C1_lift_smooth_finite_energy
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hInj : Injective j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (g : P→Y) (hg : Continuous g) (v : P→M)
    (hW : ∀ x : P,Nonempty (NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g x))
    (hWhole : NativeBishopActualWholePlaneC1 (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g v α X J)
    (hLower : (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p : M,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    let u := fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let a := fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let U := fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r
    let b := fun z=>(g z).1
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    let Eₛ := actualOpenDomainHoferEnergy α v b univ
    let Eᵢ := nativeSymplectizationHoferEnergy α v b univ
    let Eₙ := nativeEndNormalizedFirstOrderHoferEnergy α v b univ
    let L := liminf (fun n=>actualOpenDomainHoferEnergy α (u n) (a n) (U n)) atTop
    NativeBishopActualWholePlaneSmooth j u a U g v α X J ∧
      (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ ∧ (∃ z : P,(b z,v z)≠(b 0,v 0)) ∧
      Eᵢ=Eₛ ∧ Eₛ=Eₙ ∧ Eₛ≤L ∧ L≤cap ∧ cap<(∞:ℝ≥0∞) := by
  classical
  intro u a U b cap Eₛ Eᵢ Eₙ L
  let W := fun x=>Classical.choice (hW x)
  let η := fun x=>nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
    (nativeBishopActualChartCylindricalJ α X J (W x).chart 0)
  have hη (x : P) : 0<η x :=
    (native_bishop_frozen_CR_perturbation_threshold (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J (W x).chart 0)).1
  let B : ∀ x,NativeBishopActualSmallSignedCRWindow (W x) α X J (η x) :=
    fun x=>Classical.choice (actual_native_bishop_same_original_affine_chart_small_signed_window
      Bishop hr j hj S κ g hg x (W x) hα hX hJ hJJ (hJs ((W x).v x)) hPos hV hι hK hKV (η x) (hη x)).1
  have hs := hWhole.same_whole_plane_native_smooth_from_actual_windows hj hInj W η B (fun _=>le_rfl)
  have hv : ContMDiff IP IE ∞ v := contMDiff_snd.comp hs.native_smooth
  have hb : ContDiff ℝ ∞ b := contDiff_fst.comp hs.observed_smooth
  obtain ⟨hEqual,hUpper,hCap,hFinite,hExt⟩ :=
    actual_native_bishop_same_far_C1_whole_plane_hofer_suprema_bounded Bishop hr j hj hInj
      S κ g v hW hWhole hα hX hPos hV hι hK hKV
  have hE := hExt ⟨hv,hb⟩
  have hI : Eᵢ=nativeFirstOrderHoferEnergy α v b univ :=
    native_symplectization_hofer_energy_eq_first_order_of_C1 α hα v b univ
      (contMDiff_snd.comp hWhole.native_C1) (contDiff_fst.comp hWhole.observed_C1)
  exact ⟨hs,hLower,hWhole.actual_lift_nonconstant_of_center_derivative hLower,
    hI.trans hE.symm,hE.trans hEqual,hE.trans_le hUpper,hCap,hFinite⟩

#print axioms NativeBishopActualWholePlaneC1.actual_lift_nonconstant_of_center_derivative
#print axioms actual_native_bishop_same_fixed_far_C1_lift_smooth_finite_energy
end CannasHarness.Smooth.Ch11HoferNativeBubble
