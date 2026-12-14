import CannasHarness.Chapter11HoferNativeBishopInteriorJetCutoff

/-! One actual fixed inner window and an L² budget for the Hessian
columns of the same original smooth projected affine rows. Uses
the true frozen value and no replacement or extra subsequence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1120000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "IP" => 𝓘(ℝ,P)
local notation "IE" => 𝓘(ℝ,E)

theorem NativeBishopActualSmallSignedCRWindow.same_actual_local_hessian_energy
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let K := A 0
    let C := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K
    let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
    let f := fun n z=>W.chart (a n z,u n z)
    ∃ D : ℝ,0≤D ∧ ∀ᶠ n in atTop,∀ e : P,‖e‖≤1→
      nativeBishopCRTrueInteriorJetEnergy (nativeBishopCRJet (f n) e) x (B.domainRadius/4)≤
        nativeBishopCRInteriorCutoffCap (Module.finBasis ℝ F) K (B.domainRadius/2) D C G (B.coeffOneCap*G^2) := by
  intro A K C G f
  let r := B.domainRadius/4
  let b := B.domainRadius/2
  let β := 3*B.domainRadius/8
  have hr : 0<r := div_pos B.domain_pos (by norm_num)
  have hβr : r<β := by dsimp [r,β]; linarith [B.domain_pos]
  have hbβ : β<b := by dsimp [b,β]; linarith [B.domain_pos]
  have hbR : b<B.domainRadius := half_lt_self B.domain_pos
  have hb : r<b := hβr.trans hbβ
  let ψ : ContDiffBump x := ⟨r,β,hr,hβr⟩
  let χ := (ψ : P→ℝ)
  have hχ : ContDiff ℝ ∞ χ := ψ.contDiff
  have hS : tsupport χ⊆ball x b := by rw [ψ.tsupport_eq]; exact closedBall_subset_ball hbβ
  have hP : EqOn χ (fun _=>(1:ℝ)) (ball x r) :=
    fun _ hz=>ψ.one_of_mem_closedBall (ball_subset_closedBall hz)
  obtain ⟨D,hD⟩ := (isCompact_closedBall x b).bddAbove_image
    ((hχ.continuous_fderiv (by simp)).norm.continuousOn)
  refine ⟨max 0 D,le_max_left _ _,?_⟩
  have hε := (native_bishop_frozen_CR_perturbation_threshold (Module.finBasis ℝ F) K).1
  have hC₀ : 0≤C := add_nonneg (norm_nonneg _) hε.le
  have hK : ∀ v : F,K (K v)=-v := B.center_square
  filter_upwards [B.same_actual_rows,B.same_actual_linearized_rows] with n hn hn'
  intro e he
  let Q := nativeBishopCRJet (f n) e
  let F₀ := nativeBishopCRLinearizedForce A (f n) e
  have hB : closedBall x b⊆ball x B.domainRadius := closedBall_subset_ball hbR
  have hNear (z : P) (hz : z∈closedBall x b) :
      ‖A (f n z)-K‖≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K :=
    ((hn.2.2.2 z (hB hz)).2.2.le).trans hη
  have hAC : ContinuousOn (A∘f n) (closedBall x b) := by
    intro z hz
    have hY := B.target_actual (closedBall_subset_closedBall (half_le_self B.target_pos.le)
      (hn.2.1 z (ball_subset_closedBall (hB hz))).2)
    have hAz : ContinuousAt A (f n z) := (B.coefficient_smooth.continuousOn _ hY).continuousAt
      (((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).open_target.mem_nhds hY)
    have hFz : ContinuousAt (f n) z := (hn.2.2.1.continuousOn z (hB hz)).continuousAt
      (isOpen_ball.mem_nhds (hB hz))
    exact (hAz.comp hFz).continuousWithinAt
  have hNorm (z : P) (hz : z∈closedBall x b) : ‖A (f n z)‖≤C := by
    calc
      ‖A (f n z)‖=‖(A (f n z)-K)+K‖ := by rw [sub_add_cancel]
      _ ≤ ‖A (f n z)-K‖+‖K‖ := norm_add_le _ _
      _ ≤ C := by dsimp [C]; rw [add_comm]; exact add_le_add_right (hNear z hz) _
  apply native_bishop_CR_interior_cutoff_original_jet_bound (Module.finBasis ℝ F) K hK
    (A∘f n) Q F₀ x B.domainRadius r b hr hb hbR (hn' e he).1 hAC hNear
    (fun z hz=>((hn' e he).2 z (hB hz)).1)
    χ hχ hS hP (max 0 D) C G (B.coeffOneCap*G^2) (le_max_left _ _) hC₀
  intro z hz
  have hχv : ‖χ z‖≤1 := by
    change |ψ z|≤1
    rw [abs_of_nonneg ψ.nonneg]
    exact ψ.le_one
  have hχD : ‖fderiv ℝ χ z‖≤max 0 D :=
    (hD (mem_image_of_mem _ hz)).trans (le_max_right _ _)
  have hQ : ‖Q z‖≤G := by
    change ‖fderiv ℝ (f n) z e‖≤G
    calc
      _ ≤ ‖fderiv ℝ (f n) z‖*‖e‖ := (fderiv ℝ (f n) z).le_opNorm _
      _ ≤ G*1 := mul_le_mul (hn.2.2.2 z (hB hz)).1 he (norm_nonneg _) (by dsimp [G]; positivity)
      _ = G := mul_one G
  exact ⟨hχv,hχD,hNorm z hz,hQ,((hn' e he).2 z (hB hz)).2⟩

theorem actual_native_bishop_select_frozen_elliptic_window
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    (W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x) (hg : Continuous g)
    (α : Form E M 1) (hα : α.IsSmooth) (X : SmoothVectorField E M) (hX : IsReebVectorField α X)
    (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J (W.v x)) (extChartAt IE (W.v x)).target)
    (hOrig : ∀ n,IsOpen (U n) ∧ ContMDiffOn IP IE ∞ (u n) (U n) ∧
      ContDiffOn ℝ ∞ (a n) (U n) ∧ ∀ q∈U n,CylindricalCRAt α X (J (u n q)) (u n) (a n) q)
    (hObs : ∀ n q,q∈U n→DifferentiableAt ℝ (fun z=>(a n z,j (u n z))) q ∧
      ‖fderiv ℝ (fun z=>(a n z,j (u n z))) q‖≤4) :
    let K := nativeBishopActualChartCylindricalJ α X J W.chart 0
    let ε := nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K
    let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
    let f := fun n z=>W.chart (a n z,u n z)
    ∃ B : NativeBishopActualSmallSignedCRWindow W α X J ε,∃ D : ℝ,0≤D ∧
      ∀ᶠ n in atTop,∀ e : P,‖e‖≤1→
        nativeBishopCRTrueInteriorJetEnergy (nativeBishopCRJet (f n) e) x (B.domainRadius/4)≤
          nativeBishopCRInteriorCutoffCap (Module.finBasis ℝ F) K (B.domainRadius/2) D
            (‖K‖+ε) G (B.coeffOneCap*G^2) := by
  intro K ε G f
  obtain ⟨B⟩ := actual_native_bishop_same_affine_uniform_small_signed_window W hg α hα X hX J hJ hJJ
    hJs hOrig hObs ε (native_bishop_frozen_CR_perturbation_threshold (Module.finBasis ℝ F) K).1
  exact ⟨B,B.same_actual_local_hessian_energy le_rfl⟩

#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_local_hessian_energy
#print axioms actual_native_bishop_select_frozen_elliptic_window
end CannasHarness.Smooth.Ch11HoferNativeBubble
