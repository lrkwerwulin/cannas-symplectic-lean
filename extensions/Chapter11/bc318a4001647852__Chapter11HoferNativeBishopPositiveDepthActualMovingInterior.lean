import CannasHarness.Chapter11HoferNativeBishopBoundedCayleyTrueInteriorSignedCR
import CannasHarness.Chapter11HoferNativeCayleyCenterNonzeroTrueGradient

/-! The actual finite strictly positive radial-depth centers are
eventually inside a genuine signed interior window. One nonzero
prelimit jet bound survives the true Cayley and linear source maps;
no convergence of those jets is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1050000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)

theorem native_bishop_cayley_half_scale_twice (x : P) :
    nativeBishopCayleyHalfScale ((2:ℝ) • x)=x := by
  change (1/2:ℝ) • ((2:ℝ) • x)=x
  rw [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]

theorem actual_native_cayley_half_moving_observation_operator_lower
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (b : P) (hb : b∈nativeHoferRoundDisk r)
    (w : P→ℝ×V) (hw : DifferentiableAt ℝ w b)
    (hW : (1/2:ℝ)≤ρ*‖fderiv ℝ w b‖) :
    let T := nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b)
    let Z := nativeCayleyOriginalCenterPoint r ρ b
    (1/32:ℝ)≤‖fderiv ℝ (w∘T∘nativeBishopCayleyHalfScale) ((2:ℝ) • Z)‖ := by
  let q := nativeCayleyRadialDir b
  let k := nativeCayleyCenterEndFactor r ρ b
  let e := q*(k:ℂ)^2
  let B := nativeCayleyProdMultiplier e
  let Bi := nativeCayleyProdMultiplier e⁻¹
  let T := nativeCayleyDiskChart r ρ q
  let Z := nativeCayleyOriginalCenterPoint r ρ b
  let x := (2:ℝ) • Z
  let s := nativeBishopCayleyHalfScale
  let A := (ρ/2) • fderiv ℝ w b
  let f := w∘T∘s
  obtain ⟨hz,_,hTZ,_,_⟩ := actual_native_Cayley_original_center_inverse hr hρ b hb
  obtain ⟨hDT,hI,hBi⟩ := actual_native_Cayley_inverse_center_normalized_operator hr hρ b hb
  have hs : s x=Z := native_bishop_cayley_half_scale_twice Z
  have hT : T Z=b := hTZ
  have hDT' : fderiv ℝ T Z=ρ • B := hDT
  have hI' : B.comp Bi=ContinuousLinearMap.id ℝ P := hI
  have hBi' : ‖Bi‖≤8 := hBi
  have hDive : DifferentiableAt ℝ T (s x) :=
    hs.symm ▸ (native_cayley_left_hasFDerivAt hr hρ q Z hz.le).differentiableAt
  have hw' : DifferentiableAt ℝ w (T (s x)) := by rw [hs,hT]; exact hw
  have hF := hw'.hasFDerivAt.comp x (hDive.hasFDerivAt.comp x s.hasFDerivAt)
  have hDer : fderiv ℝ f x=A.comp B := by
    change HasFDerivAt f ((fderiv ℝ w (T (s x))).comp ((fderiv ℝ T (s x)).comp s)) x at hF
    rw [hF.fderiv,hs,hT,hDT']
    apply ContinuousLinearMap.ext
    intro y
    change (fderiv ℝ w b) ((ρ • B) ((1/2:ℝ) • y))=
      ((ρ/2) • fderiv ℝ w b) (B y)
    simp only [smul_apply,map_smul,smul_smul,div_eq_mul_inv]
    congr 1
    ring
  have hAI : (fderiv ℝ f x).comp Bi=A := by
    rw [hDer,ContinuousLinearMap.comp_assoc,hI',ContinuousLinearMap.comp_id]
  have hALow : (1/4:ℝ)≤‖A‖ := by
    change (1/4:ℝ)≤‖(ρ/2) • fderiv ℝ w b‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hρ)]
    linarith only [hW]
  have h := calc
    (1/4:ℝ)≤‖(fderiv ℝ f x).comp Bi‖ := hAI.symm ▸ hALow
    _≤‖fderiv ℝ f x‖*‖Bi‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _≤‖fderiv ℝ f x‖*8 := mul_le_mul_of_nonneg_left hBi' (norm_nonneg _)
  change (1/32:ℝ)≤‖fderiv ℝ f x‖
  linarith

variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {a₀ : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

namespace NativeBishopActualBoundedDepthCayleyC0

def halfMovingCenter (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ) (n : ℕ) : P :=
  let k := σ (L.τ n)
  (2:ℝ) • nativeCayleyOriginalCenterPoint r (S.scale k) (S.center k)

theorem half_moving_center_observation_jet_lower
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (n : ℕ) :
    (1/32:ℝ)≤‖fderiv ℝ (fun z=>(L.halfHeight n z,j (L.halfProjection n z))) (L.halfMovingCenter n)‖ := by
  let k := σ (L.τ n)
  let ρ := S.scale k
  let b := S.center k
  let m := k+S.tail
  let u := F.projection m
  let a := F.height m
  let c := F.boundaryHeight m-a₀
  let w := fun z=>(a z-c,j (u z))
  have hIn := F.roundClosed_subset m (native_hofer_round_disk_subset_closed r (S.center_inside k))
  have hu := ((F.projection_smooth m b hIn).contMDiffAt
    ((F.isOpen_neighborhood m).mem_nhds hIn)).mdifferentiableAt (by simp)
  have ha := ((F.height_smooth m b hIn).contDiffAt
    ((F.isOpen_neighborhood m).mem_nhds hIn)).differentiableAt (by simp)
  have hJ := hj.mdifferentiableAt (x:=u b) (by simp)
  have haShift : HasFDerivAt (fun z=>a z-c) (fderiv ℝ a b) b := ha.hasFDerivAt.sub_const _
  have hw := (native_bishop_affine_observed_hasFDerivAt j u (fun z=>a z-c) b hJ hu
    haShift.differentiableAt).congr_fderiv (by rw [haShift.fderiv])
  have hOrig := (native_bishop_observed_opNorm_cap_and_normalized_lower j u a b hJ hu ha).2
  rw [(native_bishop_affine_observed_hasFDerivAt j u a b hJ hu ha).fderiv] at hOrig
  rw [←hw.fderiv] at hOrig
  have hNorm := S.center_normalized k
  change ρ*nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) u a b=1 at hNorm
  have hMul := mul_le_mul_of_nonneg_left hOrig (S.scale_pos k).le
  change ρ*nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) u a b≤
    ρ*(2*‖fderiv ℝ w b‖) at hMul
  rw [hNorm] at hMul
  exact actual_native_cayley_half_moving_observation_operator_lower hr (S.scale_pos k) b (S.center_inside k)
    w hw.differentiableAt (by linarith only [hMul])

theorem true_positive_depth_window_contains_same_original_centers
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Nontrivial E]
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hd : 0<L.d) (η : ℝ) (hη : 0<η) :
    let x : P := (-(2*L.d),0)
    ∃ (W : NativeBishopActualProjectedC0Window (E:=E) j L.halfProjection L.halfHeight
      (fun _=>nativeHoferCROpenLeft) L.clampedHalfObservation x)
      (B : NativeBishopActualSmallSignedCRWindow W α X J η),
      (∀ z∈nativeBishopClosedCayleyLeft,W.v z=L.v (nativeBishopCayleyHalfScale z)) ∧
      Tendsto L.halfMovingCenter atTop (𝓝 x) ∧
      (∀ n,(1/32:ℝ)≤‖fderiv ℝ (fun z=>(L.halfHeight n z,j (L.halfProjection n z))) (L.halfMovingCenter n)‖) ∧
      ∀ᶠ n in atTop,L.halfMovingCenter n∈ball x B.domainRadius ∧
        let k := σ (L.τ n)
        nativeBishopSelectedDiskChart S.center S.scale r k (nativeBishopCayleyHalfScale (L.halfMovingCenter n))=
          S.center k := by
  let x : P := (-(2*L.d),0)
  have hx : x.1<0 := neg_neg_of_pos (mul_pos (by norm_num) hd)
  obtain ⟨W,⟨B⟩,_,hV⟩ := L.true_bounded_cayley_signed_window_at_strict_left
    hr hj hEmb hInj hα hX hJ hJJ hJs x hx η hη
  have ht : Tendsto (fun _ : ℕ=>(2:ℝ)) atTop (𝓝 (2:ℝ)) := tendsto_const_nhds
  have hpt : (2:ℝ) • ((-L.d,0):P)=x := by
    apply Prod.ext
    · change 2*(-L.d)=-(2*L.d)
      ring
    · change 2*(0:ℝ)=0
      ring
  have hT : Tendsto L.halfMovingCenter atTop (𝓝 x) := hpt ▸ ht.smul L.center_tend
  refine ⟨W,B,hV,hT,L.half_moving_center_observation_jet_lower hr hj,?_⟩
  filter_upwards [hT.eventually (isOpen_ball.mem_nhds (mem_ball_self B.domain_pos))] with n hn
  refine ⟨hn,?_⟩
  rw [halfMovingCenter,native_bishop_cayley_half_scale_twice]
  exact (L.selected_points_strict_and_exact n).2

end NativeBishopActualBoundedDepthCayleyC0

#print axioms actual_native_cayley_half_moving_observation_operator_lower
#print axioms NativeBishopActualBoundedDepthCayleyC0.half_moving_center_observation_jet_lower
#print axioms NativeBishopActualBoundedDepthCayleyC0.true_positive_depth_window_contains_same_original_centers
end CannasHarness.Smooth.Ch11HoferNativeBubble

