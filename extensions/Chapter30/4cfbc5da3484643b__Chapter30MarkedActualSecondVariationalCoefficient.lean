import CannasHarness.Chapter30MarkedNativeForcedVariationalPicard

/-! The source of the forcing is the actual native derivative of
the actual spatial coefficient. The coefficient is evaluated at the
same selected trajectory, and its initial-point derivative is
transported by the already proved genuine operator P. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 380000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "EndX" => (X →L[ℝ] X)
local notation "VarX" => (X →L[ℝ] EndX)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "Box(" c "," r ")" => (Set.prod (Metric.closedBall c (r/2)) I)

def markedSpatialVariationDerivative (F : X × ℝ → X) (z : X × ℝ) : VarX :=
  (fderiv ℝ (markedSpatialVariation F) z).comp (ContinuousLinearMap.inl ℝ X ℝ)

theorem marked_spatial_variation_contDiffOn
    {F : X × ℝ → X} {D : Set (X × ℝ)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D) :
    ContDiffOn ℝ ∞ (markedSpatialVariation F) D := by
  have h := hF.fderiv_of_isOpen (m := ∞) hD (by simp)
  have hI : ContDiffOn ℝ ∞
      (fun _ : X × ℝ => ContinuousLinearMap.inl ℝ X ℝ) D := contDiffOn_const
  exact h.clm_comp hI

theorem marked_spatial_variation_derivative_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D) :
    ContinuousOn (markedSpatialVariationDerivative F) D := by
  have h := (marked_spatial_variation_contDiffOn hD hF).continuousOn_fderiv_of_isOpen hD (by simp)
  have hI : ContinuousOn (fun _ : X × ℝ => ContinuousLinearMap.inl ℝ X ℝ) D :=
    continuousOn_const
  exact h.clm_comp hI

theorem marked_spatial_variation_derivative_is_actual
    {F : X × ℝ → X} {D : Set (X × ℝ)} (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D)
    {p : X} {t : ℝ} (hz : (p,t) ∈ D) :
    HasFDerivAt (fun q => markedSpatialVariation F (q,t))
      (markedSpatialVariationDerivative F (p,t)) p := by
  have hA := ((marked_spatial_variation_contDiffOn hD hF) (p,t) hz).contDiffAt (hD.mem_nhds hz)
  have hD1 := (hA.differentiableAt (by simp)).hasFDerivAt
  have hI : HasFDerivAt (fun q : X => (q,t)) (ContinuousLinearMap.inl ℝ X ℝ) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
  exact HasFDerivAt.comp (E := X) (F := X × ℝ) (G := EndX) p hD1 hI

variable [CompleteSpace X]

def markedSelectedCoefficientVariation (F : X × ℝ → X) (p : X) (t : ℝ) : VarX :=
  (markedSpatialVariationDerivative F (markedPicardLimit F p t,t)).comp
    (markedSelectedVariationalOperator F p t)

/-- This is the actual derivative of the moving coefficient, not a
supplied Hessian or an independent trajectory. -/
theorem MarkedSpatialSmallWindow.selected_coefficient_hasFDerivAt
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.ball c (r/2))
    {t : ℝ} (ht : t ∈ I) :
    HasFDerivAt (fun q => markedSelectedVariationalCoefficient F q t)
      (markedSelectedCoefficientVariation F p t) p := by
  let γ := fun q : X => markedPicardLimit F q t
  have hPath := W.picard.limit_path (Metric.ball_subset_closedBall hp)
  have hD : (γ p,t) ∈ D := W.picard.path_in_domain hPath ht
  have hA := marked_spatial_variation_derivative_is_actual W.domainOpen W.fieldSmooth hD
  exact HasFDerivAt.comp (E := X) (F := X) (G := EndX) p hA (W.selected_hasFDerivAt hp ht)

theorem MarkedSpatialSmallWindow.selected_coefficient_variation_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContinuousOn (fun z : X × ℝ => markedSelectedCoefficientVariation F z.1 z.2) Box(c,r) := by
  let j : X × ℝ → X × ℝ := fun z => (markedPicardLimit F z.1 z.2,z.2)
  have hj : ContinuousOn j Box(c,r) :=
    W.picard.limit_joint_lipschitz.continuousOn.prodMk continuous_snd.continuousOn
  have hMap : MapsTo j Box(c,r) D := by
    intro z hz
    exact W.picard.path_in_domain (W.picard.limit_path hz.1) hz.2
  have hD := (marked_spatial_variation_derivative_continuousOn W.domainOpen W.fieldSmooth).comp hj hMap
  exact hD.clm_comp W.selected_operator_continuousOn

/-- Hₚ(t)[u] is the composition (DₚAₚ(t)[u]) ∘ Pₚ(t). -/
def markedSelectedSecondForcing (F : X × ℝ → X) (p : X) (t : ℝ) : VarX :=
  ((ContinuousLinearMap.compL ℝ X X X).flip (markedSelectedVariationalOperator F p t)).comp
    (markedSelectedCoefficientVariation F p t)

omit [CompleteSpace X] in
theorem marked_selected_second_forcing_apply
    (F : X × ℝ → X) (p : X) (t : ℝ) (u : X) :
    markedSelectedSecondForcing F p t u =
      (markedSelectedCoefficientVariation F p t u).comp (markedSelectedVariationalOperator F p t) :=
  rfl

theorem MarkedSpatialSmallWindow.selected_second_forcing_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContinuousOn (fun z : X × ℝ => markedSelectedSecondForcing F z.1 z.2) Box(c,r) := by
  have hR := (ContinuousLinearMap.compL ℝ X X X).flip.continuous.comp_continuousOn
    W.selected_operator_continuousOn
  exact hR.clm_comp W.selected_coefficient_variation_continuousOn

end Cannas.ActualCoisotropicAffine
