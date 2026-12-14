import CannasHarness.Chapter30MarkedNativeVariationalPicard

/-! The linear coefficient is the true spatial derivative of the
actual signed field along the actual selected solution. The same
radius is obtained from the original full derivative estimate,
then weakened only for running the already accepted nonlinear Picard
construction. These are genuine operator curves, not yet derivatives
of the nonlinear evaluation map. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

section ActualSpatialCoefficient
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "EndX" => (X →L[ℝ] X)
local notation "I" => (Icc (0 : ℝ) 1)

def markedSpatialVariation (F : X × ℝ → X) (z : X × ℝ) : EndX :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ X ℝ)

theorem marked_spatial_variation_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D) :
    ContinuousOn (markedSpatialVariation F) D := by
  have hJ : ContinuousOn (fderiv ℝ F) D :=
    hF.continuousOn_fderiv_of_isOpen hD (by simp)
  have hI : ContinuousOn (fun _ : X × ℝ => ContinuousLinearMap.inl ℝ X ℝ) D :=
    continuousOn_const
  exact hJ.clm_comp hI

theorem marked_spatial_variation_is_actual
    {F : X × ℝ → X} {D : Set (X × ℝ)}
    (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D)
    {p : X} {t : ℝ} (hz : (p,t) ∈ D) :
    HasFDerivAt (fun q => F (q,t)) (markedSpatialVariation F (p,t)) p :=
  markedClockSlice_hasFDerivAt
    (((hF (p,t) hz).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

structure MarkedSpatialSmallWindow (F : X × ℝ → X) (D : Set (X × ℝ)) (c : X) (r : ℝ) : Prop where
  domainOpen : IsOpen D
  fieldSmooth : ContDiffOn ℝ ∞ F D
  picard : MarkedPicardBallWindow F D c r
  opSmall : ∀ z ∈ Metric.closedBall c r ×ˢ I, ‖markedSpatialVariation F z‖ ≤ (1/8:ℝ)

def markedSelectedVariationalCoefficient (F : X × ℝ → X) (p : X) (t : ℝ) : EndX :=
  markedSpatialVariation F (markedPicardLimit F p t,t)

def markedSelectedVariationalOperator (F : X × ℝ → X) (p : X) : ℝ → EndX :=
  markedVariationalOperator (markedSelectedVariationalCoefficient F p)

variable [CompleteSpace X]

theorem MarkedSpatialSmallWindow.coefficient_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) :
    ContinuousOn (markedSelectedVariationalCoefficient F p) I := by
  let Γ := markedPicardLimit F p
  have hPath : MarkedPicardBallPath c r Γ := W.picard.limit_path hp
  have hG : ContinuousOn (fun t : ℝ => (Γ t,t)) I := hPath.1.prodMk continuous_id.continuousOn
  have hMap : MapsTo (fun t : ℝ => (Γ t,t)) I D := W.picard.path_in_domain hPath
  exact (marked_spatial_variation_continuousOn W.domainOpen W.fieldSmooth).comp hG hMap

theorem MarkedSpatialSmallWindow.coefficient_bound
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) :
    ∀ t ∈ I, ‖markedSelectedVariationalCoefficient F p t‖ ≤ (1/8:ℝ) := by
  have hPath := W.picard.limit_path hp
  intro t ht
  exact W.opSmall (markedPicardLimit F p t,t) ⟨hPath.2 ht,ht⟩

theorem MarkedSpatialSmallWindow.actual_selected_operator_curve
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) :
    MarkedNativeVariationalCurve (markedSelectedVariationalCoefficient F p) :=
  marked_native_variational_curve (W.coefficient_continuousOn hp) (W.coefficient_bound hp)

end ActualSpatialCoefficient

section SignedSpatialWindow
variable {G : Type} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

theorem exists_actual_marked_small_variational_window
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α) {x : E} (hx : (x,(0:N)) ∈ O) :
    let c : V := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    ∃ r : ℝ, Metric.closedBall c r ×ˢ K ⊆ D ∧ MarkedSpatialSmallWindow F D c r := by
  let c : V := (x,0)
  let F := markedRelativeMoserVector B δ α
  obtain ⟨r,hr,hD,hJ,hLip,hSpeed⟩ :=
    exists_actual_marked_buffered_spatial_lipschitz ρ η h hx (by norm_num : (0:ℝ) < 1/8)
  have hT : I ⊆ K := Icc_subset_Icc (by norm_num) (by norm_num)
  have hW : MarkedPicardBallWindow F (markedPencilLocus B δ (markedRadialCore O)) c r := by
    refine ⟨hr,fun _ hz => hD ⟨hz.1,hT hz.2⟩,h.fieldSmooth.continuousOn,?_,?_⟩
    · intro p hp t ht
      have hB : ‖p-c‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hp
      calc
        _ ≤ (1/8:ℝ)*‖p-c‖ := hSpeed p hp t (hT ht)
        _ ≤ (1/8:ℝ)*r := mul_le_mul_of_nonneg_left hB (by norm_num)
        _ ≤ r/4 := by linarith only [hr]
    · intro t ht p hp q hq
      exact (hLip t (hT ht) p hp q hq).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  refine ⟨r,hD,⟨h.jointOpen,h.fieldSmooth,hW,?_⟩⟩
  intro z hz
  have hInl : ‖ContinuousLinearMap.inl ℝ V ℝ‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ V ℝ
  calc
    ‖markedSpatialVariation F z‖ ≤ ‖fderiv ℝ F z‖*‖ContinuousLinearMap.inl ℝ V ℝ‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ F z‖*1 := mul_le_mul_of_nonneg_left hInl (norm_nonneg _)
    _ = ‖fderiv ℝ F z‖ := mul_one _
    _ ≤ (1/8:ℝ) := (hJ z.1 hz.1 z.2 (hT hz.2)).le

end SignedSpatialWindow
end Cannas.ActualCoisotropicAffine
