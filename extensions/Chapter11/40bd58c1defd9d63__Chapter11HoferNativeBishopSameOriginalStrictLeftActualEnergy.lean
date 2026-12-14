import CannasHarness.Chapter11HoferNativeBishopActualFixedOpenCayleyFatou

/-! The literal cutoff supremum of the same smooth native Cayley
limit on the actual open left is finite. The two real linear source
scales are true changes of variable on precisely that domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Metric Function Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold ENNReal Topology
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

theorem native_bishop_positive_source_scaling_preimage_exact_left (c : ℝ) (hc : 0<c) :
    nativeBubbleAffine (0:P) c ⁻¹' nativeHoferCROpenLeft=nativeHoferCROpenLeft := by
  ext x
  change (nativeBubbleAffine (0:P) c x).1<0 ↔ x.1<0
  rw [show (nativeBubbleAffine (0:P) c x).1=c*x.1 from by simp [nativeBubbleAffine]]
  constructor
  · intro h
    exact lt_of_not_ge (fun h' => (not_lt.mpr (mul_nonneg hc.le h')) h)
  · exact mul_neg_of_pos_of_neg hc

namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_bounded_Cayley_same_true_original_strict_left_energy
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {Q : Set P} (hQ : IsOpen Q) (hι : ContMDiffOn IP IE ∞ ι Q) (hK : IsCompact K) (hKQ : K⊆Q) :
    let U := nativeHoferCROpenLeft
    let b := fun z=>(L.g z).1
    let C := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    let Eₙ := fun n=>ENNReal.ofReal (nativeDiskSignedBoundaryAction α
      (F.projection (σ (L.τ n)+S.tail)) r)
    actualOpenDomainHoferEnergy α L.v b U≤liminf Eₙ atTop ∧
      liminf Eₙ atTop≤C ∧ C<(∞:ℝ≥0∞) := by
  let U := nativeHoferCROpenLeft
  let hU := native_hofer_CR_open_left_isOpen
  let k := fun n=>σ (L.τ n)
  let G := F.reindex (fun n=>k n+S.tail)
  let D := S.center∘k
  let ρ := S.scale∘k
  have hρ (n : ℕ) : 0<ρ n := S.scale_pos (k n)
  let B := fun z=>(L.g z).1
  let a := fun z=>(L.clampedHalfObservation z).1
  let v := fun z=>L.v (nativeBishopCayleyHalfScale z)
  let C := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
  let Eₙ := fun n=>ENNReal.ofReal (nativeDiskSignedBoundaryAction α (F.projection (k n+S.tail)) r)
  obtain ⟨hFin,hAll⟩ := actual_native_bishop_Cayley_fixed_height_trace_CR_energy
    G hr D ρ A hρ hα hX hJJ hPos hQ hι hK hKQ
  obtain ⟨hHG,hHN,_⟩ := L.actual_bounded_Cayley_same_half_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  have ha : ContDiffOn ℝ ∞ a U := contDiff_fst.comp_contDiffOn hHG
  have hv : ContMDiffOn IP IE ∞ v U := contMDiff_snd.comp_contMDiffOn hHN
  have hRows (n : ℕ) := L.true_half_rows_smooth_signed_CR hr hX hJJ n
  have hL := native_bishop_actual_fixed_open_hofer_energy_liminf α hα hU
    (fun n=>(hRows n).1) (fun n=>(hRows n).2.1) hv ha
    (fun z hz=>L.actual_bounded_Cayley_same_half_native_first_jets_on_left
      hr hj hEmb hInj hα hX hJ hJJ hJs z hz)
  have hOrigEnergy (n : ℕ) : actualOpenDomainHoferEnergy α (L.halfProjection n) (L.halfHeight n) U=Eₙ n := by
    let u₀ := nativeHoferBishopCayleyProjection G D ρ n
    let a₀ := nativeHoferBishopCayleyFixedHeight G D ρ A n
    have hSub : nativeHoferCROpenLeft⊆{z : P|z.1≤0} := fun z hz=>(show z.1<0 from hz).le
    obtain ⟨hu₀,ha₀⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left G hr D ρ A hρ n
    have hE : actualOpenDomainHoferEnergy α u₀ a₀ U=Eₙ n := (hAll n).2.2.1
    have hCov := actual_native_bubble_affine_hofer_energy_eq α hα u₀ a₀ hU
      (hu₀.mono hSub) (ha₀.mono hSub) 0 (1/2) 0 (by norm_num)
    have hD : nativeBubbleProjection u₀ 0 (1/2)=L.halfProjection n := by
      funext z
      change u₀ (nativeBubbleAffine 0 (1/2) z)=u₀ (nativeBishopCayleyHalfScale z)
      rw [native_bishop_cayley_half_scale_apply]
    have hA : nativeBubbleHeight a₀ 0 (1/2) 0=L.halfHeight n := by
      funext z
      change a₀ (nativeBubbleAffine 0 (1/2) z)-0=a₀ (nativeBishopCayleyHalfScale z)
      rw [sub_zero,native_bishop_cayley_half_scale_apply]
    rw [native_bishop_positive_source_scaling_preimage_exact_left _ (by norm_num),hD,hA] at hCov
    exact hCov.trans hE
  have hCap (n : ℕ) : Eₙ n≤C := by
    let u₀ := nativeHoferBishopCayleyProjection G D ρ n
    let a₀ := nativeHoferBishopCayleyFixedHeight G D ρ A n
    have hE : actualOpenDomainHoferEnergy α u₀ a₀ U=Eₙ n := (hAll n).2.2.1
    exact hE ▸ (hAll n).2.2.2 U (subset_rfl)
  obtain ⟨hOG,hON,_⟩ := L.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  have hB : ContDiffOn ℝ ∞ B U := contDiff_fst.comp_contDiffOn hOG
  have hV : ContMDiffOn IP IE ∞ L.v U := contMDiff_snd.comp_contMDiffOn hON
  let a' := nativeBubbleHeight a (0:P) 2 0
  have hFold (z : P) : nativeBubbleAffine (0:P) 2 z=nativeBishopCayleyDoubleScale z := by
    simp [nativeBubbleAffine,nativeBishopCayleyDoubleScale]
  have hScale (z : P) : nativeBishopCayleyHalfScale (nativeBishopCayleyDoubleScale z)=z :=
    native_bishop_cayley_half_scale_twice z
  have hbInv : EqOn a' B U := by
    intro z hz
    have hz' : nativeBishopCayleyDoubleScale z∈nativeBishopClosedCayleyLeft :=
      (show (nativeBishopCayleyDoubleScale z).1<0 from native_bishop_cayley_double_scale_open_left hz).le
    change (L.clampedHalfObservation (nativeBubbleAffine 0 2 z)).1-0=(L.g z).1
    rw [hFold,sub_zero,L.half_observation_eq_g_on_true_left hz',hScale]
  have hVInv : nativeBubbleProjection v 0 2=L.v := by
    funext z
    change L.v (nativeBishopCayleyHalfScale (nativeBubbleAffine 0 2 z))=L.v z
    rw [hFold,hScale]
  have hPre := native_bishop_positive_source_scaling_preimage_exact_left 2 (by norm_num)
  have hAInv := native_bubble_height_smoothOn a ha 0 2 0
  rw [hPre] at hAInv
  have hInv := actual_native_bubble_affine_hofer_energy_eq α hα v a hU hv ha 0 2 0 (by norm_num)
  rw [hPre,hVInv] at hInv
  have hEq : actualOpenDomainHoferEnergy α L.v B U=actualOpenDomainHoferEnergy α v a U :=
    (native_bishop_actual_hofer_energy_height_congr_open α hα hU L.v hV a' B hAInv hB hbInv).symm.trans hInv
  change actualOpenDomainHoferEnergy α L.v B U≤liminf Eₙ atTop ∧ liminf Eₙ atTop≤C ∧ C<(∞:ℝ≥0∞)
  rw [hEq]
  exact ⟨hL.trans_eq (congrArg (fun e : ℕ→ℝ≥0∞=>liminf e atTop) (funext hOrigEnergy)),
    (liminf_le_liminf (Eventually.of_forall hCap)).trans_eq (liminf_const C),hFin⟩


theorem actual_bounded_Cayley_same_positive_depth_true_energy_positive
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
    0<actualOpenDomainHoferEnergy α L.v (fun z=>(L.g z).1) nativeHoferCROpenLeft := by
  let b := fun z=>(L.g z).1
  let x : P := (-L.d,0)
  have hx : x∈nativeHoferCROpenLeft := show -L.d<0 from neg_neg_of_pos hd
  have hCv : Convex ℝ nativeHoferCROpenLeft := by
    intro z hz w hw a b ha hb hab
    change a*z.1+b*w.1<0
    have hz' : z.1<0 := hz
    have hw' : w.1<0 := hw
    rcases lt_or_eq_of_le ha with hpos|hz₀
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hpos hz') (mul_nonpos_of_nonneg_of_nonpos hb hw'.le)
    · have hp : 0<b := by linarith
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha hz'.le) (mul_neg_of_pos_of_neg hp hw')
  obtain ⟨hOG,hON,hCR⟩ := L.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  have hB : ContDiffOn ℝ ∞ b nativeHoferCROpenLeft := contDiff_fst.comp_contDiffOn hOG
  have hV : ContMDiffOn IP IE ∞ L.v nativeHoferCROpenLeft := contMDiff_snd.comp_contMDiffOn hON
  obtain ⟨z,hz,hG⟩ := (L.actual_positive_depth_same_original_limit_nonconstant
    hr hj hEmb hInj hα hX hJ hJJ hJs hd).2.2.2.2
  have hNC : (b z,L.v z)≠(b x,L.v x) := by
    intro he
    apply hG
    have hin (q : P) : L.g q=(b q,j (L.v q)) := Prod.ext rfl (L.common_original_projection q).symm
    rw [hin z,hin x]
    exact congrArg (fun t : ℝ×M=>(t.1,j t.2)) he
  exact actual_hofer_supremum_positive_of_nonconstant α hα X hX (fun p w=>J p w) L.v
    native_hofer_CR_open_left_isOpen hCv.isPreconnected hV b hB hCR (fun p=>map_zero (J p))
    hStrict ⟨z,hz,x,hx,hNC⟩

end NativeBishopActualBoundedDepthCayleyC0

#print axioms native_bishop_positive_source_scaling_preimage_exact_left
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_bounded_Cayley_same_true_original_strict_left_energy
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_bounded_Cayley_same_positive_depth_true_energy_positive
end CannasHarness.Smooth.Ch11HoferNativeBubble

