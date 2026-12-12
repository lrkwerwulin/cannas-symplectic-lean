import CannasHarness.Chapter28LocalizedCornerGeneratingPotential
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 25000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualLocalizedMarkedSymplecticCorrection
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28ActualRegularBookShearTransfer
open CannasHarness.Chapter28ActualBookPolarInverseTangent
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28RelativeCornerPhaseAngle
open CannasHarness.Chapter28LiteralEuclideanTransitionPhase
open CannasHarness.Chapter28CornerNativeRadialData
open CannasHarness.Chapter28ActualCornerGeneratingFunction
open CannasHarness.Chapter28ActualPhaseGaugeMap
open CannasHarness.Chapter28ActualGeneratedGaugeSymplectic
open CannasHarness.Chapter28LocalizedCornerGeneratingPotential
open CannasHarness.Chapter28FiniteComplexRealSlice

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "V" => (ι→ℝ)
local notation "C" => (ι→ℂ)
local notation "P" => (V×V)

omit [DecidableEq ι] in
/-- A closed moment ball staying below the polydisk upper bounds has
an actual compact complex preimage wholly inside the original disk. -/
theorem actualMomentBall_compact_in_complex_disk (c : V) (s r : ℝ) (hr : 0<r)
    (hU : closedBall c s⊆Set.pi univ (fun _ : ι↦Iio (r^2))) :
    IsCompact (actualComplexMomentRadii (ι:=ι) ⁻¹' closedBall c s) ∧
      (actualComplexMomentRadii (ι:=ι) ⁻¹' closedBall c s)⊆actualComplexPolydisk r := by
  let K : Set C := actualComplexMomentRadii ⁻¹' closedBall c s
  have hD : K⊆actualComplexPolydisk r := by
    intro z hz i hi
    have h : ‖z i‖^2<r^2 := hU hz i hi
    change ‖z i‖<r
    by_contra! h'
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (add_nonneg (norm_nonneg (z i)) hr.le)]
  have hK : IsClosed K := isClosed_closedBall.preimage actualComplexMomentRadii_contDiff.continuous
  let B : Set C := Set.pi univ (fun _ : ι↦closedBall (0:ℂ) r)
  have hB : IsCompact B := isCompact_univ_pi (fun _↦isCompact_closedBall _ _)
  have hKB : K⊆B := by
    intro z hz i hi
    have hi' : ‖z i‖<r := hD hz i hi
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact hi'.le
  exact ⟨hB.of_isClosed_subset hK hKB,hD⟩

variable (F : (ι→ℂ)→(ι→ℂ)) (r : ℝ) (hr : 0<r)
  (hF : ContDiffOn ℝ ∞ F (actualComplexPolydisk r))
  (hN : ∀z∈actualComplexPolydisk r,∀i : ι,‖F z i‖=‖z i‖)
  (hEq : ∀z∈actualComplexPolydisk r,∀t : ι→Circle,F (finiteCircleRotate t z)=finiteCircleRotate t (F z))
  (hSym : ∀z∈actualComplexPolydisk r,∀v w : ι→ℂ,
    complexEuclideanSymplecticTensor (fderiv ℝ F z v) (fderiv ℝ F z w)=
      complexEuclideanSymplecticTensor v w)
local notation "D" => finiteHalfMomentCorner (ι:=ι) (r^2)
local notation "A" => euclideanTransitionPhase F
local notation "Disk" => actualComplexPolydisk (ι:=ι) r

include hr hF hN hEq hSym in
/-- Actual compactly supported marked symplectic correction. Starting
with the genuine raw local-model transition, construct an ordinary
smooth invertible symplectic gauge on the original open complex disk.
It agrees with the original transition near the relative seam point
and is the identity outside a compact set contained in that disk.
This is a single-model gluing correction, not global Delzant gluing. -/
theorem actualCompactMarkedSymplecticCorrection_exists (c : V) (hc : c∈D) :
    ∃ s t : ℝ,0<s ∧ s<t ∧
      ∃ G H : C→C,
        ContDiffOn ℝ ∞ G Disk ∧ ContDiffOn ℝ ∞ H Disk ∧
        MapsTo G Disk Disk ∧ MapsTo H Disk Disk ∧
        Function.LeftInverse H G ∧ Function.RightInverse H G ∧
        (∀z∈Disk,∀v w : C,
          complexEuclideanSymplecticTensor (fderiv ℝ G z v) (fderiv ℝ G z w)=
            complexEuclideanSymplecticTensor v w) ∧
        (∀z∈Disk,actualComplexMomentRadii z∈ball c s→G z=F z) ∧
        (∀z : C,actualComplexMomentRadii z∉closedBall c t→G z=z ∧ H z=z) ∧
        IsCompact (actualComplexMomentRadii (ι:=ι) ⁻¹' closedBall c t) ∧
        (actualComplexMomentRadii (ι:=ι) ⁻¹' closedBall c t)⊆Disk := by
  obtain ⟨e,he,b,_hb,hφ,_hφ0,_hPrim,hFpolar⟩ :=
    actualEuclideanCornerGeneratingFunction_exists F r hr hF hN hEq hSym c hc
  let φ := cornerRadialPotential (cornerPeriodOneLift A c) b
  let U : Set V := Set.pi univ (fun _ : ι↦Iio (r^2))
  have hU : IsOpen U := isOpen_set_pi finite_univ fun _ _↦isOpen_Iio
  have hcU : c∈U := fun i hi↦(hc i hi).2
  obtain ⟨δ,hδ,hBδ⟩ := Metric.isOpen_iff.mp hU c hcU
  let k : ℝ := min e δ
  have hk : 0<k := lt_min he hδ
  let χ : ContDiffBump c := ⟨k/3,2*k/3,by linarith,by linarith⟩
  have hOutK : χ.rOut<k := by change 2*k/3<k;linarith
  have hOutE : χ.rOut<e := hOutK.trans_le (min_le_left _ _)
  have hOutδ : χ.rOut<δ := hOutK.trans_le (min_le_right _ _)
  have hKsubset : closedBall c χ.rOut⊆U :=
    (closedBall_subset_ball hOutδ).trans hBδ
  have ⟨hCompact,hPacked⟩ := actualMomentBall_compact_in_complex_disk c χ.rOut r hr hKsubset
  let ψ := localizedCornerPotential c χ φ (A c)
  have hφ' : ContDiffOn ℝ ∞ φ (D∩ball c e) := by rw [inter_comm];exact hφ
  have hψ : ContDiffOn ℝ ∞ ψ D := localizedCornerPotential_contDiffOn c χ φ (A c) D e hOutE hφ'
  have hUD : UniqueDiffOn ℝ D := finiteHalfMomentCorner_uniqueDiff _ (sq_pos_of_pos hr)
  let τ := cornerWithinGradient ψ D
  let G := actualBookPhaseGauge τ
  let H := actualBookPhaseGauge (-τ)
  have ⟨hG,hH,hS,hL,hRi⟩ := actualGradientBookGauge_symplectic ψ r hr hψ
  refine ⟨χ.rIn,χ.rOut,χ.rIn_pos,χ.rIn_lt_rOut,G,H,hG,hH,
    actualBookPhaseGauge_mapsTo_disk τ r,actualBookPhaseGauge_mapsTo_disk (-τ) r,hL,hRi,hS,?_,?_,hCompact,hPacked⟩
  · intro z hz hZ
    let p := finiteBookPolarValueInverse z
    have hp : finiteBookPolar (fun _↦(1:ℂ)) p=z := finiteBookPolar_right_inverse z
    have hqD : p.2∈D := actualComplexMomentRadii_mapsTo_half r hr hz
    have hqB : p.2∈ball c χ.rIn := hZ
    have hqE : p.2∈ball c e := (ball_subset_ball (χ.rIn_lt_rOut.trans hOutE).le) hqB
    have hτ : τ p.2=cornerWithinGradient φ (ball c e∩D) p.2+fixedBookPhaseAngles (A c) := by
      have h0 := localizedCornerPotential_gradient_inner c χ φ (A c) D e hOutE hUD hφ' p.2 hqD hqB
      rw [inter_comm D (ball c e)] at h0
      exact h0
    have hf := hFpolar p ⟨hqE,hqD⟩
    have hg := actualBookPhaseGauge_polar_eq τ p (fun i↦(hqD i (mem_univ i)).1)
    rw [hp] at hf hg
    refine hg.trans (Eq.trans ?_ hf.symm)
    funext i
    change bookPolarScalar 1 (p.1 i+τ p.2 i,p.2 i)=
      bookPolarScalar (A c i) (p.1 i+cornerWithinGradient φ (ball c e∩D) p.2 i,p.2 i)
    rw [hτ,Pi.add_apply]
    exact bookPolarScalar_anchor_absorbed (A c) i (euclideanTransitionPhase_unit F r hr hF hN c hc i)
      (p.1 i) (cornerWithinGradient φ (ball c e∩D) p.2 i) (p.2 i)
  · intro z hz
    let q := actualComplexMomentRadii z
    have h0 : τ q=0 := by
      have hEq0 := localizedCornerPotential_eventually_zero c χ φ (A c) q hz
      unfold τ cornerWithinGradient
      funext i
      rw [hEq0.fderivWithin_eq_of_nhds,fderivWithin_zero]
      rfl
    constructor <;> funext i
    · change bookPolarAngularFactor (τ q i)*z i=z i
      rw [h0,Pi.zero_apply,bookPolarAngularFactor,mul_zero,Circle.exp_zero,Circle.coe_one,one_mul]
    · change bookPolarAngularFactor (-(τ q i))*z i=z i
      rw [h0,Pi.zero_apply,neg_zero,bookPolarAngularFactor,mul_zero,Circle.exp_zero,Circle.coe_one,one_mul]
end CannasHarness.Chapter28ActualLocalizedMarkedSymplecticCorrection
