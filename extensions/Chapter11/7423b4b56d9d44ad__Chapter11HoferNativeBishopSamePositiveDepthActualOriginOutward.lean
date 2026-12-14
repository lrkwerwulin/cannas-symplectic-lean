import CannasHarness.Chapter11HoferNativeBishopSameNonzeroJetHeightBelowCeiling
import CannasHarness.Chapter11HoferNativeBishopObservedHeightGapWithoutSeamChart

/-! No separate positive height gap is now assumed at the same
true positive-depth center. The original seam normal output uses
the previously frozen barrier requiring no seam chart or C¹ limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_bounded_Cayley_same_positive_depth_original_center_strict_height_gap
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d) :
    0<A-(L.g ((-L.d,0):P)).1 := by
  let x : P := (-L.d,0)
  let U := nativeHoferCROpenLeft
  let b := fun z=>(L.g z).1
  have hU : IsOpen U := native_hofer_CR_open_left_isOpen
  have hx : x∈U := show -L.d<0 from neg_neg_of_pos hd
  obtain ⟨hOG,hON,hCR⟩ := L.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  have ha : ContDiffOn ℝ ∞ b U := contDiff_fst.comp_contDiffOn hOG
  have hu : ContMDiffOn IP IE ∞ L.v U := contMDiff_snd.comp_contMDiffOn hON
  have haD := ((ha x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have huD := ((hu x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hjD := hj.mdifferentiableAt (x:=L.v x) (by simp)
  have hG : L.g=(fun z=>(b z,j (L.v z))) := by
    funext z
    apply Prod.ext
    · rfl
    · exact (L.common_original_projection z).symm
  have hNZ : (1/16:ℝ)≤‖fderiv ℝ L.g x‖ :=
    (L.actual_positive_depth_same_original_limit_nonconstant hr hj hEmb hInj hα hX hJ hJJ hJs hd).2.2.2.1
  have hJet : ¬(fderiv ℝ b x=0 ∧ mfderiv IP IE L.v x=0) := by
    rintro ⟨hA₀,hU₀⟩
    let P₀ := (mfderiv IE IV j (L.v x))
    have hZero : fderiv ℝ L.g x=0 := by
      rw [hG,(native_bishop_affine_observed_hasFDerivAt j L.v b x hjD huD haD).fderiv]
      change (fderiv ℝ b x).prod (P₀.comp (mfderiv IP IE L.v x))=0
      rw [hA₀,hU₀,ContinuousLinearMap.comp_zero]
      apply ContinuousLinearMap.ext
      intro q
      simp
    rw [hZero,norm_zero] at hNZ
    norm_num at hNZ
  have hTop (z : P) (hz : z∈U) : b z≤A :=
    L.actual_bounded_Cayley_same_original_height_le_fixed_seam hr hα hX hStrict z
      (show z.1<0 from hz).le
  exact native_bishop_true_CR_nonzero_jet_strict_height_below_actual_ceiling
    α hα X hX J L.v b hU hu ha hCR hStrict A x hx hTop hJet

omit [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V] in
theorem actual_bounded_Cayley_same_center_stable_native_gap_from_limit
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hGap : 0<A-(L.g ((-L.d,0):P)).1) :
    ∃ ε>0,∀ᶠ n in atTop,
      let k := σ (L.τ n)
      ε≤F.boundaryHeight (k+S.tail)-F.height (k+S.tail) (S.center k) := by
  let x : P := (-L.d,0)
  let k := fun n=>σ (L.τ n)
  let w := fun n=>F.boundaryHeight (k n+S.tail)-F.height (k n+S.tail) (S.center (k n))
  let ε := (A-(L.g x).1)/2
  have hε : 0<ε := half_pos hGap
  have hFn : Continuous (fun q : ℝ×V=>A-q.1) := continuous_const.sub continuous_fst
  have hC : Tendsto w atTop (𝓝 (A-(L.g x).1)) := by
    apply ((hFn.tendsto (L.g x)).comp L.actual_selected_values_tend).congr
    intro n
    change A-(F.height (k n+S.tail) (S.center (k n))-(F.boundaryHeight (k n+S.tail)-A))=
      F.boundaryHeight (k n+S.tail)-F.height (k n+S.tail) (S.center (k n))
    ring
  have hε' : ε<A-(L.g x).1 := half_lt_self hGap
  exact ⟨ε,hε,(hC.eventually (Ioi_mem_nhds hε')).mono (fun _ hn=>hn.le)⟩

theorem actual_bounded_Cayley_same_positive_depth_original_gap_and_seam_outward
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d) :
    0<A-(L.g ((-L.d,0):P)).1 ∧
    ∃ ε>0,∃ η>0,∀ᶠ n in atTop,
      let k := σ (L.τ n)
      let T := nativeCayleyDiskChart r (S.scale k) (nativeCayleyRadialDir (S.center k))
      let p := T (0:P)
      let a := fun q=>F.height (k+S.tail) (T q)-(F.boundaryHeight (k+S.tail)-A)
      ε≤F.boundaryHeight (k+S.tail)-F.height (k+S.tail) (S.center k) ∧ p∈nativeRoundBoundary r ∧
      η≤fderiv ℝ a (0:P) domainS ∧
      η/(S.scale k)≤nativeHoferOriginalOutwardHeightJet r (F.height (k+S.tail)) p := by
  have hG := L.actual_bounded_Cayley_same_positive_depth_original_center_strict_height_gap
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd
  obtain ⟨ε,hε,hA⟩ := L.actual_bounded_Cayley_same_center_stable_native_gap_from_limit hG
  obtain ⟨_,η,hη,hJet⟩ := L.same_selected_height_gap_forces_origin_outward hr hα hX hJJ
    (native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict) ε hε hA
  refine ⟨hG,ε,hε,η,hη,?_⟩
  filter_upwards [hA,hJet] with n hn hD
  let k := σ (L.τ n)
  have hP := ((native_cayley_cartesian_bijective_boundary hr (S.scale_pos k) _
    (native_cayley_radial_dir_unit (S.center k))).mapsTo (show (0:P).1=0 from rfl)).1
  exact ⟨hn,hP,hD⟩

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_bounded_Cayley_same_positive_depth_original_center_strict_height_gap
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_bounded_Cayley_same_center_stable_native_gap_from_limit
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_bounded_Cayley_same_positive_depth_original_gap_and_seam_outward
end CannasHarness.Smooth.Ch11HoferNativeBubble

