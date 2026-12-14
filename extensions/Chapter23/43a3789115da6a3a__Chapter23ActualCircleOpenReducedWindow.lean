import CannasHarness.Chapter23ActualCircleLocalReducedSmooth
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! On the identical genuine quotient coordinates of Cannas §23.1
b007, the actual varying reduced coefficient keeps its original
nonzero sign on a true open disk. The stock alternating derivative
expression in dimension two vanishes. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Function Filter Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Ch23CircleOpenReducedWindow
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleSameCoordinateCharts
  Ch23CircleFourCoordinateReduction Ch23CircleFourNativeTangent
  Ch23CircleLocalReducedSmooth

variable (μ : Amb → ℝ) (flow : ℝ × Amb → Amb) (s : Eta → Amb) (u p : Amb)
  (h : AdaptedLocalResult flow s μ u p) (w : Amb → Two 4)

private theorem signed_from_half_close {d e : ℝ} (hd : d ≠ 0)
    (hNear : |e - d| < |d| / 2) : 0 < d * e ∧ |d| / 2 < |e| := by
  obtain ⟨hLower,hUpper⟩ := abs_lt.mp hNear
  rcases lt_or_gt_of_ne hd with hn | hp
  · rw [abs_of_neg hn] at hUpper ⊢
    have he : e < 0 := by linarith
    rw [abs_of_neg he]
    exact ⟨mul_pos_of_neg_of_neg hn he,by linarith⟩
  · rw [abs_of_pos hp] at hLower ⊢
    have he : 0 < e := by linarith
    rw [abs_of_pos he]
    exact ⟨mul_pos hp he,by linarith⟩

/-- A nonzero coefficient on the same actual transverse 2-form
makes its radical literally zero. -/
theorem localTransverseForm_nondegenerate_of_nonzero (y : Eta)
    (hd : localD μ flow s u p h w y ≠ 0) :
    ∀ a : Eta, (∀ b : Eta, localTransverseForm μ flow s u p h w y ![a,b] = 0) → a = 0 := by
  intro a ha
  have h₁ := ha (axis (1 : Fin 2))
  have h₀ := ha (axis (0 : Fin 2))
  rw [localTransverseForm_literal_D] at h₁ h₀
  have hOne : localD μ flow s u p h w y * a 0 = 0 := by simpa [axis] using h₁
  have hZero : localD μ flow s u p h w y * (-a 1) = 0 := by simpa [axis] using h₀
  have ha0 : a 0 = 0 := (mul_eq_zero.mp hOne).resolve_left hd
  have ha1 : a 1 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left hd)
  funext j
  fin_cases j
  · exact ha0
  · exact ha1

/-- True sign stability and a quantitative lower bound, on a
genuine open ball in the actual transverse real chart. -/
theorem actual_reduced_sign_stable_window
    (hw : ContDiffAt ℝ ∞ w p) (h0 : localD μ flow s u p h w 0 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Metric.ball (0 : Eta) ε,
      0 < localD μ flow s u p h w 0 * localD μ flow s u p h w y ∧
      |localD μ flow s u p h w 0| / 2 < |localD μ flow s u p h w y| ∧
      ∀ a : Eta, (∀ b : Eta, localTransverseForm μ flow s u p h w y ![a,b] = 0) → a = 0 := by
  let D := localD μ flow s u p h w
  have hD : ContinuousAt D 0 := (localD_smooth μ flow s u p h w hw).continuousAt
  have hR : 0 < |D 0| / 2 := div_pos (abs_pos.mpr h0) (by norm_num)
  have hN := hD.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
    (show D 0 ∈ Metric.ball (D 0) (|D 0| / 2) by simpa only [Metric.mem_ball,dist_self] using hR))
  obtain ⟨ε,hε,hclose⟩ := Metric.eventually_nhds_iff_ball.mp hN
  refine ⟨ε,hε,fun y hy ↦ ?_⟩
  have hNear : |D y - D 0| < |D 0| / 2 := by
    simpa only [mem_preimage,Metric.mem_ball,Real.dist_eq] using hclose y hy
  obtain ⟨hSign,hLower⟩ := signed_from_half_close h0 hNear
  have hn : D y ≠ 0 := by
    intro he
    rw [he,mul_zero] at hSign
    exact (lt_irrefl 0) hSign
  exact ⟨hSign,hLower,localTransverseForm_nondegenerate_of_nonzero μ flow s u p h w y hn⟩

variable {G : Type} [Group G] [MulAction G (ZeroFiber μ)] (hp : μ p = 0)

/-- A single actual open coordinate ball works both for the true
quotient section and for orientation/nondegeneracy of the same
varying tensor. -/
theorem actual_same_quotient_reduced_window
    (γ : ℝ → G) (s₀ : Eta → ZeroFiber μ)
    (κ : OpenPartialHomeomorph (ActualQuotient (G := G) μ) Eta)
    (hκs : ∀ᶠ y : Eta in 𝓝 0, q (G := G) μ (s₀ y) ∈ κ.source ∧ κ (q (G := G) μ (s₀ y)) = y)
    (hAct : (fun z : ℝ × Eta ↦ ((γ z.1 • s₀ z.2 : ZeroFiber μ)).val)
      =ᶠ[𝓝 0] fun z ↦ flow (z.1,s z.2))
    (hw : ContDiffAt ℝ ∞ w p) (h0 : localD μ flow s u p h w 0 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Metric.ball (0 : Eta) ε,
      (q (G := G) μ (levelSection μ flow s u p hp h y) ∈ κ.source ∧
        κ (q (G := G) μ (levelSection μ flow s u p hp h y)) = y) ∧
      0 < localD μ flow s u p h w 0 * localD μ flow s u p h w y ∧
      |localD μ flow s u p h w 0| / 2 < |localD μ flow s u p h w y| ∧
      ∀ a : Eta, (∀ b : Eta, localTransverseForm μ flow s u p h w y ![a,b] = 0) → a = 0 := by
  obtain ⟨δ,hδ,hD⟩ := actual_reduced_sign_stable_window μ flow s u p h w hw h0
  obtain ⟨ρ,hρ,hq⟩ := Metric.eventually_nhds_iff_ball.mp
    (levelSection_actual_right_inverse μ flow s u p hp h γ s₀ κ hκs hAct)
  exact ⟨min δ ρ,lt_min hδ hρ,fun y hy ↦
    ⟨hq y (Metric.ball_subset_ball (min_le_right _ _) hy),
     hD y (Metric.ball_subset_ball (min_le_left _ _) hy)⟩⟩

variable {L F : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace L (ZeroFiber μ)] [ChartedSpace F (ActualQuotient (G := G) μ)]

private def center (μ : Amb → ℝ) (p : Amb) (hp : μ p = 0) : ZeroFiber μ := ⟨p,hp⟩

local notation "P₀" => (center μ p hp)
local notation "Q₀" => (q (G := G) μ)
local notation "SameOld" => NativeAdaptedCircleFourAt (E := Amb) (L := L) (F := F) μ Q₀ P₀

/-- Recover the original center nonzero coefficient from the existing
same-chart tangent package. The prior center nondegeneracy calculation
is used verbatim, not expanded or run again. -/
theorem original_center_D_nonzero
    (a : SameOld)
    (ha : ∀ z, a.a z = ambientInverseRaw μ flow s u p h z)
    (hb : a.b = zeroChart μ flow s u p hp h)
    (hHam : ∀ v : Amb, w p ![actualOrbitVelocity μ Q₀ P₀ a,v] =
      (mfderiv 𝓘(ℝ,Amb) 𝓘(ℝ,ℝ) μ p : Amb →L[ℝ] ℝ) v)
    (hND : ∀ a : Amb, (∀ b : Amb, w p ![a,b] = 0) → a = 0) :
    localD μ flow s u p h w 0 ≠ 0 := by
  let A := ambientInverseRaw μ flow s u p h
  have hB0 : includeZero (a.b P₀) = 0 := by
    rw [hb]
    change includeZero (zeroChart μ flow s u p hp h ⟨p,hp⟩) = 0
    rw [zeroChart_center μ flow s u p hp h,map_zero]
  have hA : ambientChartDerivative μ Q₀ P₀ a = fderiv ℝ (A : V 4 → Amb) 0 := by
    unfold ambientChartDerivative
    rw [hB0,mfderiv_eq_fderiv]
    exact congrArg (fun f : V 4 → Amb ↦ fderiv ℝ f 0) (funext ha)
  let Wc := actualCoordinateTensor μ Q₀ P₀ a (w p)
  have hCW : ∀ v : V 4, evaluate Wc (axis 0) v = v 1 :=
    coordinate_hamilton_from_actual μ Q₀ P₀ a (w p) hHam
  have hCWn : ∀ v : V 4, (∀ w' : V 4, evaluate Wc v w' = 0) → v = 0 :=
    coordinate_nondegenerate_from_actual μ Q₀ P₀ a (w p) hND
  have hDn := transverse_ne_zero Wc hCW hCWn
  have hT : localTransverseForm μ flow s u p h w 0 = reducedAt Wc := by
    rw [localTransverseForm_matches_center_coordinate_tensor]
    change reducedAt ((w p).compContinuousLinearMap (fderiv ℝ (A : V 4 → Amb) 0)) =
      reducedAt ((w p).compContinuousLinearMap (ambientChartDerivative μ Q₀ P₀ a))
    rw [hA]
  have hD0 : localD μ flow s u p h w 0 = transverse Wc := by
    unfold localD
    rw [hT]
    have he := reducedAt_evaluate Wc hCW (axis 0) (axis 1)
    change (reducedAt Wc) ![axis 0,axis 1] = _ at he
    simpa [axis] using he
  exact hD0.symm ▸ hDn

/-- Every genuine alternating three-form on the two real quotient
coordinates is zero: each three-vector tuple is linearly dependent. -/
theorem actual_eta_three_forms_zero (a : Eta [⋀^Fin 3]→L[ℝ] ℝ) : a = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hn : ¬ LinearIndependent ℝ v := by
    intro hi
    have hf := hi.fintype_card_le_finrank
    norm_num [Eta] at hf
  exact a.toAlternatingMap.map_linearDependent v hn

/-- The literally expanded native exterior-derivative expression of
the same actual two-form vanishes. This uses the resident original
stock alternator, not a substitute exterior operator; the module
providing the named `extDeriv` constant is not imported here. -/
theorem same_form_stock_three_alternation_zero (y : Eta) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (localTransverseForm μ flow s u p h w) y) = 0 :=
  actual_eta_three_forms_zero _

#print axioms original_center_D_nonzero
#print axioms actual_same_quotient_reduced_window
#print axioms same_form_stock_three_alternation_zero
end CannasHarness.Ch23CircleOpenReducedWindow
