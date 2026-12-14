import CannasHarness.Chapter30MarkedSignedContractionCancellation

/-! The literal selected solution and its actual operator Picard
curve give zero derivative of the moving two-form on the entire
closed clock. Constancy then identifies the genuine spatial
pullback, not just the formal evaluation of a candidate matrix. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 590000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

variable {G : Type} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)

def markedSelectedPencilSlot (B δ : X → Two) (F : X × ℝ → X) (p u v : X) (t : ℝ) : ℝ :=
  markedAffinePencil B δ (markedPicardLimit F p t,t)
    ![markedSelectedVariationalOperator F p t u,markedSelectedVariationalOperator F p t v]

private theorem marked_clm_clock_derivative
    {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →L[ℝ] V) {f : ℝ → U} {a : U} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt f a S t) :
    HasDerivWithinAt (fun s => L (f s)) (L a) S t := by
  let J := ContinuousLinearMap.toSpanSingleton ℝ a
  have hJ : HasFDerivWithinAt f J S t := h.hasFDerivWithinAt
  have hL : HasFDerivAt L L (f t) := L.hasFDerivAt
  have hC : HasFDerivWithinAt (fun s => L (f s)) (L.comp J) S t :=
    hL.comp_hasFDerivWithinAt t hJ
  exact hC.hasDerivWithinAt.congr_deriv (by
    simp only [ContinuousLinearMap.comp_apply,J,ContinuousLinearMap.toSpanSingleton_apply_one])

omit [CompleteSpace E] [CompleteSpace N] in
theorem marked_pencil_two_slots_hasDerivWithinAt
    {σ : ℝ → Two} {a b : ℝ → X} {S : Set ℝ} {t : ℝ}
    {dσ : Two} {da db : X}
    (hσ : HasDerivWithinAt σ dσ S t) (ha : HasDerivWithinAt a da S t)
    (hb : HasDerivWithinAt b db S t) :
    HasDerivWithinAt (fun s => σ s ![a s,b s])
      (dσ ![a t,b t]+σ t ![da,b t]+σ t ![a t,db]) S t := by
  let L : Two →L[ℝ] (X →L[ℝ] Cov) := markedTwoContract
  have hL : HasDerivWithinAt (fun s => L (σ s)) (L dσ) S t :=
    marked_clm_clock_derivative (U := Two) (V := X →L[ℝ] Cov) (f := σ) L hσ
  have h₁ : HasDerivWithinAt (fun s => L (σ s) (a s)) (L dσ (a t)+L (σ t) da) S t :=
    HasDerivWithinAt.clm_apply (𝕜 := ℝ) (F := X) (G := Cov) hL ha
  have h₂ : HasDerivWithinAt (fun s => L (σ s) (a s) (b s))
      ((L dσ (a t)+L (σ t) da) (b t)+L (σ t) (a t) db) S t :=
    HasDerivWithinAt.clm_apply (𝕜 := ℝ) (F := X) (G := ℝ) h₁ hb
  have hEq : (fun s => L (σ s) (a s) (b s)) = fun s => σ s ![a s,b s] := by
    funext s
    exact markedTwoContract_apply (σ s) (a s) (b s)
  rw [hEq] at h₂
  refine h₂.congr_deriv ?_
  change markedTwoContract dσ (a t) (b t)+markedTwoContract (σ t) da (b t)+
    markedTwoContract (σ t) (a t) db = _
  simp only [markedTwoContract_apply]

theorem marked_selected_pencil_slot_has_zero_clock_derivative
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)) c r)
    (hp : p ∈ Metric.closedBall c (r/2))
    (hα : ∀ q ∈ markedRadialCore O, DifferentiableAt ℝ α q)
    (hExt : ∀ q ∈ markedRadialCore O, markedExteriorOne α q = δ q)
    (u v : X) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (markedSelectedPencilSlot B δ (markedRelativeMoserVector B δ α) p u v)
      0 I t := by
  let F := markedRelativeMoserVector B δ α
  let γ := markedPicardLimit F p
  let P := markedSelectedVariationalOperator F p
  let q := γ t
  let A := markedSelectedVariationalCoefficient F p t
  let σ := fun s : ℝ => markedAffinePencil B δ (γ s,s)
  let σt := fun z : X => markedAffinePencil B δ (z,t)
  let Dσ := fderiv ℝ σt q
  obtain ⟨_,hPath,hSol⟩ := W.picard.limit_solves_unit hp
  have hD : (q,t) ∈ markedPencilLocus B δ (markedRadialCore O) :=
    W.picard.path_in_domain hPath ht
  have hQ : q ∈ markedRadialCore O := hD.1.1
  have hγ : HasDerivWithinAt γ (F (q,t)) I t := hSol t ht
  have hσ : HasDerivWithinAt σ (Dσ (F (q,t))+δ q) I t :=
    marked_actual_pencil_along_clock_derivative h.jointOpen h.pencilSmooth hD hγ
  have H := W.actual_selected_operator_curve hp
  have hu : HasDerivWithinAt (fun s => P s u) (A (P t u)) I t := H.eval_ode u ht
  have hv : HasDerivWithinAt (fun s => P s v) (A (P t v)) I t := H.eval_ode v ht
  have hD' := marked_pencil_two_slots_hasDerivWithinAt hσ hu hv
  change HasDerivWithinAt (fun s => σ s ![P s u,P s v]) 0 I t
  refine hD'.congr_deriv ?_
  rw [ContinuousAlternatingMap.add_apply]
  have hC : Dσ (F (q,t)) ![P t u,P t v]+δ q ![P t u,P t v]+
      σ t ![A (P t u),P t v]+σ t ![P t u,A (P t v)] = 0 :=
    marked_actual_signed_pencil_variational_cancel ρ η h hD (hα q hQ) (hExt q hQ) (P t u) (P t v)
  exact hC

theorem marked_selected_pencil_slot_constant
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)) c r)
    (hp : p ∈ Metric.closedBall c (r/2))
    (hα : ∀ q ∈ markedRadialCore O, DifferentiableAt ℝ α q)
    (hExt : ∀ q ∈ markedRadialCore O, markedExteriorOne α q = δ q)
    (u v : X) {t : ℝ} (ht : t ∈ I) :
    markedSelectedPencilSlot B δ (markedRelativeMoserVector B δ α) p u v t = B p ![u,v] := by
  let F := markedRelativeMoserVector B δ α
  let Q := markedSelectedPencilSlot B δ F p u v
  have hD (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt Q 0 I s :=
    marked_selected_pencil_slot_has_zero_clock_derivative ρ η h W hp hα hExt u v hs
  have hB := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD
    (fun _ _ => by norm_num : ∀ s ∈ I, ‖(0:ℝ)‖ ≤ (0:ℝ))
    (convex_Icc 0 1) (by norm_num : (0:ℝ) ∈ I) ht
  have hEq : Q t = Q 0 := sub_eq_zero.mp <| norm_eq_zero.mp <|
    le_antisymm (hB.trans_eq (zero_mul _)) (norm_nonneg _)
  have hInit : markedPicardLimit F p 0 = p := (W.picard.limit_solves_unit hp).1
  have hP0 : markedSelectedVariationalOperator F p 0 = ContinuousLinearMap.id ℝ X :=
    (W.actual_selected_operator_curve hp).initial
  change Q t = _
  rw [hEq]
  change markedAffinePencil B δ (markedPicardLimit F p 0,0)
    ![markedSelectedVariationalOperator F p 0 u,markedSelectedVariationalOperator F p 0 v] = _
  rw [hInit,markedAffinePencil_zero,hP0,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply]

/-- Actual full two-form equality, at each clock including its
endpoints. The Jacobian in the pullback is the native unrestricted
spatial derivative already identified with the true operator. -/
theorem marked_selected_pencil_actual_pullback
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)) c r)
    (hp : p ∈ Metric.ball c (r/2))
    (hα : ∀ q ∈ markedRadialCore O, DifferentiableAt ℝ α q)
    (hExt : ∀ q ∈ markedRadialCore O, markedExteriorOne α q = δ q)
    {t : ℝ} (ht : t ∈ I) :
    markedTwoPullback (fun q => markedPicardLimit (markedRelativeMoserVector B δ α) q t)
      (fun q => markedAffinePencil B δ (q,t)) p = B p := by
  ext w
  have hw : (![w 0,w 1] : Fin 2 → X) = w := by
    funext i
    fin_cases i <;> rfl
  rw [← hw,markedTwoPullback_slots,(W.selected_hasFDerivAt hp ht).fderiv]
  exact marked_selected_pencil_slot_constant ρ η h W (Metric.ball_subset_closedBall hp)
    hα hExt (w 0) (w 1) ht

end Cannas.ActualCoisotropicAffine
