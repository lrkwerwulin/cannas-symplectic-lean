import CannasHarness.Chapter28ActualPhaseGaugeMap
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualGeneratedGaugeSymplectic
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28ActualRegularBookShearTransfer
open CannasHarness.Chapter28ActualBookPolarInverseTangent
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28LiteralEuclideanTransitionPhase
open CannasHarness.Chapter28ActualCornerGeneratingFunction
open CannasHarness.Chapter28ActualCornerGradientSymmetry
open CannasHarness.Chapter28ActualPhaseGaugeMap

variable {ι : Type} [Fintype ι]
local notation "V" => (ι→ℝ)
local notation "C" => (ι→ℂ)
local notation "P" => (V×V)

theorem continuous_complexEuclideanSymplecticTensor :
    Continuous (fun p : C×C ↦ complexEuclideanSymplecticTensor p.1 p.2) := by
  unfold complexEuclideanSymplecticTensor complexCoordinateArea
  apply continuous_finsetSum
  intro i _
  have h₁ : Continuous (fun p : C×C↦p.1 i) := (continuous_apply i).comp continuous_fst
  have h₂ : Continuous (fun p : C×C↦p.2 i) := (continuous_apply i).comp continuous_snd
  exact ((Complex.continuous_re.comp h₁).mul (Complex.continuous_im.comp h₂)).sub
    ((Complex.continuous_im.comp h₁).mul (Complex.continuous_re.comp h₂))

/-- The genuine reverse direction on the positive marked chart.
Polar tangent surjectivity is used explicitly to test all original
complex tangent vectors, not just the selected polar directions. -/
theorem regularComplex_symplectic_of_actualBookShear
    (F : C→C) (τ : V→V) (S : Set V) (hS : IsOpen S)
    (p : P) (hpS : p.2∈S) (hp : ∀i,0<p.2 i)
    (B : C→L[ℝ]C) (A : V→L[ℝ]V)
    (hF : HasFDerivAt F B (finiteBookPolar (fun _↦(1:ℂ)) p))
    (hτ : HasFDerivAt τ A p.2)
    (hSym : ∀u v : V,cornerDot v (A u)=cornerDot u (A v))
    (hEq : ∀y : P,y.2∈S→F (finiteBookPolar (fun _↦(1:ℂ)) y)=
      finiteBookPolar (fun _↦(1:ℂ)) (actualBookAngleShear τ y)) :
    ∀v w : C,complexEuclideanSymplecticTensor (B v) (B w)=complexEuclideanSymplecticTensor v w := by
  let e : C := fun _↦1
  have hU : ∀i,‖e i‖=1 := fun _↦norm_one
  have hp' : ∀i,0<(actualBookAngleShear τ p).2 i := hp
  have hE : (F∘finiteBookPolar e)=ᶠ[𝓝 p] (finiteBookPolar e∘actualBookAngleShear τ) := by
    filter_upwards [(hS.preimage continuous_snd).mem_nhds hpS] with y hy
    exact hEq y hy
  have hF1 := hF.comp p (finiteBookPolar_hasFDerivAt e p hp)
  have hF2 := (finiteBookPolar_hasFDerivAt e (actualBookAngleShear τ p) hp').comp p
    (actualBookAngleShear_hasFDerivAt τ p A hτ)
  have he : B.comp (finiteBookPolarDifferential e p)=
      (finiteBookPolarDifferential e (actualBookAngleShear τ p)).comp (actualBookAngleShearCLM A) :=
    hF1.fderiv.symm.trans (hE.fderiv_eq.trans hF2.fderiv)
  intro v w
  have hs := finiteBookPolarDifferential_surjective e p hU hp
  obtain ⟨v',hv'⟩ := hs v
  obtain ⟨w',hw'⟩ := hs w
  rw [←hv',←hw']
  change complexEuclideanSymplecticTensor ((B.comp (finiteBookPolarDifferential e p)) v')
    ((B.comp (finiteBookPolarDifferential e p)) w')=
      complexEuclideanSymplecticTensor (finiteBookPolarDifferential e p v') (finiteBookPolarDifferential e p w')
  rw [he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    finiteBookPolar_actual_pullback e _ _ _ hU hp',finiteBookPolar_actual_pullback e _ _ _ hU hp]
  exact congrArg ((-Real.pi)*·) ((cornerAngleShear_symplectic_iff A).mpr hSym v' w')

/-- The actual noncollapsed part of the polydisk. -/
def actualPositiveComplexPolydisk (r : ℝ) : Set C :=
  Set.pi univ (fun _ : ι↦{z : ℂ|‖z‖<r}∩({(0:ℂ)}ᶜ))

omit [Fintype ι] in
theorem actualPositiveComplexPolydisk_subset (r : ℝ) :
    actualPositiveComplexPolydisk (ι:=ι) r⊆actualComplexPolydisk r :=
  fun _ hz i hi↦(hz i hi).1

omit [Fintype ι] in
theorem actualComplexPolydisk_subset_closure_positive (r : ℝ) :
    actualComplexPolydisk (ι:=ι) r⊆closure (actualPositiveComplexPolydisk r) := by
  intro z hz
  unfold actualPositiveComplexPolydisk
  rw [closure_pi_set]
  intro i hi
  have hO : IsOpen {y : ℂ|‖y‖<r} := isOpen_lt continuous_norm continuous_const
  have hN : z i∈closure ({(0:ℂ)}ᶜ) := by
    rw [(dense_compl_singleton (0:ℂ)).closure_eq]
    exact mem_univ _
  exact hO.inter_closure ⟨hz i hi,hN⟩

/-- Actual symplecticity on the original complex disk, INCLUDING
points with any collapsed coordinates. Closedness is genuinely
evaluated on the ordinary positive interior of the real moment box. -/
theorem actualBookPhaseGauge_symplectic_of_closed
    (τ : V→V) (r : ℝ) (hr : 0<r) (hτ : ContDiffOn ℝ ∞ τ (finiteHalfMomentCorner (r^2)))
    (hClosed : ∀q∈finitePositiveMomentCorner (r^2),∀u v : V,
      cornerDot v (fderiv ℝ τ q u)=cornerDot u (fderiv ℝ τ q v)) :
    ∀z∈actualComplexPolydisk r,∀v w : C,
      complexEuclideanSymplecticTensor (fderiv ℝ (actualBookPhaseGauge τ) z v)
        (fderiv ℝ (actualBookPhaseGauge τ) z w)=complexEuclideanSymplecticTensor v w := by
  let F := actualBookPhaseGauge τ
  let D := actualComplexPolydisk (ι:=ι) r
  let S := actualPositiveComplexPolydisk (ι:=ι) r
  let Q := finitePositiveMomentCorner (ι:=ι) (r^2)
  have hF := actualBookPhaseGauge_contDiffOn_complex τ r hr hτ
  have hD := actualComplexPolydisk_isOpen (ι:=ι) r
  have hQ := finitePositiveMomentCorner_isOpen (ι:=ι) (r^2)
  have hQS := finitePositiveMomentCorner_subset_half (ι:=ι) (r^2)
  have hSD := actualPositiveComplexPolydisk_subset (ι:=ι) r
  have hFS (z : C) (hz : z∈S) : ∀v w : C,
    complexEuclideanSymplecticTensor (fderiv ℝ F z v) (fderiv ℝ F z w)=
      complexEuclideanSymplecticTensor v w := by
    let p := finiteBookPolarValueInverse z
    have hProd : finiteBookPolar (fun _↦(1:ℂ)) p=z := finiteBookPolar_right_inverse z
    have hq : p.2∈Q := by
      intro i hi
      have hn : z i≠0 := (hz i hi).2
      have hn' : 0<‖z i‖ := norm_pos_iff.mpr hn
      have hb := (hz i hi).1
      change ‖z i‖<r at hb
      change ‖z i‖^2∈Ioo (0:ℝ) (r^2)
      exact ⟨sq_pos_of_pos hn',by nlinarith [mul_pos (sub_pos.mpr hb) (add_pos hr hn')]⟩
    have hp (i : ι) : 0<p.2 i := (hq i (mem_univ i)).1
    have hFA : HasFDerivAt F (fderiv ℝ F z) z :=
      ((hF.contDiffAt (hD.mem_nhds (hSD hz))).differentiableAt (by simp)).hasFDerivAt
    have hFA' : HasFDerivAt F (fderiv ℝ F z) (finiteBookPolar (fun _↦(1:ℂ)) p) := hProd ▸ hFA
    have hτA : HasFDerivAt τ (fderiv ℝ τ p.2) p.2 :=
      (((hτ.mono hQS).contDiffAt (hQ.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    exact regularComplex_symplectic_of_actualBookShear F τ Q hQ p hq hp _ _ hFA' hτA
      (hClosed p.2 hq) (fun y hy↦actualBookPhaseGauge_polar_eq τ y (fun i↦(hy i (mem_univ i)).1.le))
  intro z hz v w
  let G := fun y : C↦complexEuclideanSymplecticTensor (fderiv ℝ F y v) (fderiv ℝ F y w)
  have hFD : ContinuousOn (fderiv ℝ F) D := (hF.fderiv_of_isOpen hD (by simp : (0:ℕ∞ω)+1≤∞)).continuousOn
  have hc₁ := (ContinuousLinearMap.apply ℝ C v).continuous.comp_continuousOn hFD
  have hc₂ := (ContinuousLinearMap.apply ℝ C w).continuous.comp_continuousOn hFD
  have hG : ContinuousOn G D := continuous_complexEuclideanSymplecticTensor.comp_continuousOn (hc₁.prodMk hc₂)
  have hConst : MapsTo G S ({complexEuclideanSymplecticTensor v w} : Set ℝ) :=
    fun y hy↦mem_singleton_iff.mpr (hFS y hy v w)
  have h := ((hG z hz).mono hSD).mem_closure
    (actualComplexPolydisk_subset_closure_positive r hz) hConst
  simpa only [isClosed_singleton.closure_eq,mem_singleton_iff,G,F] using h

variable [DecidableEq ι]

/-- The actual period-one rotation from a relative smooth scalar
generating function has a true smooth inverse and preserves the
literal Euclidean tensor across all collapsed complex coordinates. -/
theorem actualGradientBookGauge_symplectic (φ : V→ℝ) (r : ℝ) (hr : 0<r)
    (hφ : ContDiffOn ℝ ∞ φ (finiteHalfMomentCorner (r^2))) :
    let τ := cornerWithinGradient φ (finiteHalfMomentCorner (r^2))
    ContDiffOn ℝ ∞ (actualBookPhaseGauge τ) (actualComplexPolydisk r) ∧
      ContDiffOn ℝ ∞ (actualBookPhaseGauge (-τ)) (actualComplexPolydisk r) ∧
      (∀z∈actualComplexPolydisk r,∀v w : C,
        complexEuclideanSymplecticTensor (fderiv ℝ (actualBookPhaseGauge τ) z v)
          (fderiv ℝ (actualBookPhaseGauge τ) z w)=complexEuclideanSymplecticTensor v w) ∧
      Function.LeftInverse (actualBookPhaseGauge (-τ)) (actualBookPhaseGauge τ) ∧
      Function.RightInverse (actualBookPhaseGauge (-τ)) (actualBookPhaseGauge τ) := by
  let τ := cornerWithinGradient φ (finiteHalfMomentCorner (r^2))
  have hτ : ContDiffOn ℝ ∞ τ (finiteHalfMomentCorner (r^2)) :=
    cornerWithinGradient_contDiffOn φ _ hφ (finiteHalfMomentCorner_uniqueDiff _ (sq_pos_of_pos hr))
  refine ⟨actualBookPhaseGauge_contDiffOn_complex τ r hr hτ,
    actualBookPhaseGauge_contDiffOn_complex (-τ) r hr hτ.neg,?_,actualBookPhaseGauge_two_sided τ⟩
  exact actualBookPhaseGauge_symplectic_of_closed τ r hr hτ
    (cornerWithinGradient_regular_symmetry φ _ _ hφ (finitePositiveMomentCorner_isOpen _)
      (finitePositiveMomentCorner_subset_half _))
end CannasHarness.Chapter28ActualGeneratedGaugeSymplectic
