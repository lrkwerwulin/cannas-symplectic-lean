import CannasHarness.Chapter28ActualMarkedOneFormCoordinates
import CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
import CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive
import CannasHarness.Chapter28ActualRelativeSmoothPhaseCoboundary
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousAlternatingMap
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28ActualMarkedOneFormCoordinates
open CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
open CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualExponentialPhaseLog
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28ActualRelativeSmoothPhaseCoboundary

variable {K J : Type} [Fintype K] [DecidableEq K]
local notation "V" => (K→ℝ)
local notation "A₁" => (V [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (V [⋀^Fin 2]→L[ℝ] ℝ)

def actualPeriodCorrectionPhase (η : V→A₁) (x : V) (k : K) : Circle :=
  actualPeriodPhase (fun y↦actualMarkedOneFormCoordinates (-η y) k) x

theorem actualPeriodCorrectionPhase_smooth (D : Set V) (η : V→A₁)
    (hη : ContDiffOn ℝ ∞ η D) (k : K) :
    ContDiffOn ℝ ∞ (fun x=>(actualPeriodCorrectionPhase η x k:ℂ)) D :=
  actualPeriodPhase_complex_smooth D _ (contDiffOn_pi.mp (actualMarkedOneFormCoordinates_contDiffOn D
    (fun x↦-η x) hη.neg) k)

/-- The minus sign is forced by the original angle-first tensor:
the correction exponential contributes minus dη, not plus dη. -/
theorem actualPeriodCorrectionPhase_curvature (D : Set V) (η : V→A₁)
    (hη : ContDiffOn ℝ ∞ η D) (x : V) (hx : x∈D) (hD : UniqueDiffWithinAt ℝ D x) :
    actualRelativePhaseDefect D (actualPeriodCorrectionPhase η) x = -extDerivWithin η D x := by
  let τ : V→V := fun y↦actualMarkedOneFormCoordinates (-η y)
  have hτ : ContDiffOn ℝ ∞ τ D := actualMarkedOneFormCoordinates_contDiffOn D (fun x↦-η x) hη.neg
  have hτD : DifferentiableWithinAt ℝ τ D x := (hτ x hx).differentiableWithinAt (by simp)
  have hForm : (fun y↦actualMarkedOneForm (τ y))=(fun y↦-η y) :=
    funext fun y↦actualMarkedOneFormCoordinates_inverse (-η y)
  unfold actualRelativePhaseDefect
  change actualMarkedPhaseCurvature (actualMarkedPhaseLog D
    (fun y k↦actualPeriodPhase (fun z↦τ z k) y) x) = _
  rw [actualMarkedPeriodPhaseLog_eq D τ x hD hτD,
    ←actualMarkedOneForm_extDerivWithin τ D x hD hτD,hForm]
  simpa only [neg_one_smul] using extDerivWithin_fun_smul (-1:ℝ) η hD

/-- Correct the actual relative phase cochain simultaneously on all
patches without changing its multiplicative coboundary. The genuine
corrected phase has zero signed symplectic shear at all walls. -/
theorem exists_actualDefectFreeRelativePhaseCochain
    (D : Set V) (hClosed : IsClosed D) (hD : Convex ℝ D) (hInt : (interior D).Nonempty)
    (U : J→Set V) (hU : ∀ i,IsOpen (U i)) (hCover : ∀ x∈D,∃ i,x∈U i)
    (b : J→V→K→Circle) (g : J→J→V→K→Circle)
    (hb : ∀ i k,ContDiffOn ℝ ∞ (fun x=>(b i x k:ℂ)) (D∩U i))
    (hg : ∀ i j k,ContDiffOn ℝ ∞ (fun x=>(g i j x k:ℂ)) (D∩(U i∩U j)))
    (hCob : ∀ i j x,x∈D∩(U i∩U j)→∀ k,b j x k=g i j x k*b i x k)
    (hSym : ∀ i j x,x∈D∩(U i∩U j)→∀ u v : V,
      cornerDot v (actualMarkedPhaseLog D (g i j) x u)=cornerDot u (actualMarkedPhaseLog D (g i j) x v)) :
    ∃ b' : J→V→K→Circle,
      (∀ i k,ContDiffOn ℝ ∞ (fun x=>(b' i x k:ℂ)) (D∩U i)) ∧
      (∀ i j x,x∈D∩(U i∩U j)→∀ k,b' j x k=g i j x k*b' i x k) ∧
      (∀ i x,x∈D∩U i→actualRelativePhaseDefect D (b' i) x=0) := by
  obtain ⟨β,hβ,hβd,hβeq⟩ := exists_actualGlobalRelativePhaseDefect D U b g hD hInt hU hb hg hCob hSym hCover
  obtain ⟨p,hp⟩ := hInt
  let η := actualConvexRadialOneForm β p
  have hη : ContDiffOn ℝ ∞ η D := actualConvexRadialOneForm_smooth D hClosed hD ⟨p,hp⟩ β hβ p (interior_subset hp)
  have hηd (x : V) (hx : x∈D) : extDerivWithin η D x=β x :=
    actualConvexRadialOneForm_extDerivWithin D hClosed hD ⟨p,hp⟩ β hβ hβd p x (interior_subset hp) hx
  let a := actualPeriodCorrectionPhase η
  have ha (i : J) (k : K) : ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) (D∩U i) :=
    (actualPeriodCorrectionPhase_smooth D η hη k).mono inter_subset_left
  let b' (i : J) (x : V) (k : K) := a x k*b i x k
  refine ⟨b',?_,?_,?_⟩
  · intro i k
    change ContDiffOn ℝ ∞ (fun x=>(a x k*b i x k:Circle).val) (D∩U i)
    exact (ha i k).mul (hb i k)
  · intro i j x hx k
    change a x k*b j x k = g i j x k*(a x k*b i x k)
    rw [hCob i j x hx k]
    ac_rfl
  · intro i x hx
    have hDiff := uniqueDiffOn_convex hD ⟨p,hp⟩
    have hAdd := actualMarkedPhaseLog_eq_add D (U i) hDiff (hU i) a (b i) (b' i)
      (ha i) (hb i) (fun _ _ _↦rfl) x hx
    have hCurv : actualRelativePhaseDefect D a x = -β x :=
      (actualPeriodCorrectionPhase_curvature D η hη x hx.1 (hDiff x hx.1)).trans
        (congrArg Neg.neg (hηd x hx.1))
    calc
      actualRelativePhaseDefect D (b' i) x =
          actualRelativePhaseDefect D a x+actualRelativePhaseDefect D (b i) x := by
        exact (congrArg (actualMarkedPhaseCurvature (K:=K)) hAdd).trans (map_add _ _ _)
      _ = 0 := by rw [hCurv,←hβeq i hx,neg_add_cancel]

/-- Direct original multiplicative cocycle version: no initial
cochain, global relative primitive, or arbitrary argument is supplied. -/
theorem exists_actualDefectFreeRelativePhaseOfCocycle [Fintype J]
    (D : Set V) (hCompact : IsCompact D) (hD : Convex ℝ D) (hInt : (interior D).Nonempty)
    (U : J→Set V) (hU : ∀ i,IsOpen (U i)) (hCover : D⊆⋃ i,U i)
    (g : J→J→V→K→Circle)
    (hg : ∀ i j k,ContDiffOn ℝ ∞ (fun x=>(g i j x k:ℂ)) ((D∩U i)∩U j))
    (hG : ∀ k i j x,x∈D→x∈U k→x∈U i→x∈U j→g k i x*g i j x=g k j x)
    (hSym : ∀ i j x,x∈D∩(U i∩U j)→∀ u v : V,
      cornerDot v (actualMarkedPhaseLog D (g i j) x u)=cornerDot u (actualMarkedPhaseLog D (g i j) x v)) :
    ∃ b : J→V→K→Circle,
      (∀ i k,ContDiffOn ℝ ∞ (fun x=>(b i x k:ℂ)) (D∩U i)) ∧
      (∀ i j x,x∈D∩(U i∩U j)→b j x=g i j x*b i x) ∧
      (∀ i x,x∈D∩U i→actualRelativePhaseDefect D (b i) x=0) := by
  obtain ⟨b,hb,hCob⟩ := exists_actual_smooth_phase_coboundary D hCompact hD hInt U hU hCover g hg hG
  obtain ⟨b',hb',hCob',hZ⟩ := exists_actualDefectFreeRelativePhaseCochain D hCompact.isClosed hD hInt U hU
    (fun _ hx↦mem_iUnion.mp (hCover hx)) b g hb
    (fun i j k↦by simpa only [inter_assoc] using hg i j k)
    (fun i j x hx k↦congrFun (hCob i j x ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩) k) hSym
  exact ⟨b',hb',fun i j x hx↦funext fun k↦hCob' i j x hx k,hZ⟩
end CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection
