import CannasHarness.Chapter28ActualMarkedPhaseCurvature
import Mathlib.Analysis.Convex.Topology
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousAlternatingMap
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28RelativeCornerSymplecticShear
variable {K : Type} [Fintype K]
local notation "V" => (K→ℝ)
local notation "A₂" => (V [⋀^Fin 2]→L[ℝ] ℝ)

/-- The actual form measuring the prescribed gauge's signed
symplectic defect. The moment-domain is not extended at walls. -/
def actualRelativePhaseDefect (D : Set V) (a : V→K→Circle) (x : V) : A₂ :=
  actualMarkedPhaseCurvature (actualMarkedPhaseLog D a x)

theorem actualRelativePhaseDefect_apply (D : Set V) (a : V→K→Circle) (x : V) (v w : V×V) :
    actualRelativePhaseDefect D a x ![v.2,w.2]=
      cornerCanonicalTensor (cornerAngleShear (actualMarkedPhaseLog D a x) v)
        (cornerAngleShear (actualMarkedPhaseLog D a x) w)-cornerCanonicalTensor v w := by
  rw [actualRelativePhaseDefect,actualMarkedPhaseCurvature_apply,cornerAngleShear_expansion]
  change cornerDot w.2 (actualMarkedPhaseLog D a x v.2)-
      cornerDot v.2 (actualMarkedPhaseLog D a x w.2)=_
  ring

theorem actualRelativePhaseDefect_smooth (D U : Set V) (hD : UniqueDiffOn ℝ D) (hU : IsOpen U)
    (a : V→K→Circle) (ha : ∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) (D∩U)) :
    ContDiffOn ℝ ∞ (actualRelativePhaseDefect D a) (D∩U) :=
  (actualMarkedPhaseCurvature (K:=K)).contDiff.comp_contDiffOn (actualMarkedPhaseLog_within_smooth D U hD hU a ha)

/-- Each local defect is genuinely within-closed on the original
base, via the actual argument and the native identity d²=0. -/
theorem actualRelativePhaseDefect_closed (D U : Set V) (hD : Convex ℝ D)
    (hInt : (interior D).Nonempty) (hU : IsOpen U) (a : V→K→Circle)
    (ha : ∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) (D∩U)) :
    ∀ x∈D∩U,extDerivWithin (actualRelativePhaseDefect D a) D x=0 := by
  intro x hx
  have hUD := uniqueDiffOn_convex hD hInt
  obtain ⟨W,hW,hxW,_hWU,τ,hτ,hDτ⟩ :=
    exists_actualMarkedPhaseLocalArgument D U hUD hU a ha x hx
  have hxDW : x∈D∩W := ⟨hx.1,hxW⟩
  have hUnique := hUD.inter hW
  have hForm : ContDiffOn ℝ ∞ (fun y↦actualMarkedOneForm (τ y)) (D∩W) :=
    (actualMarkedOneForm (K:=K)).contDiff.comp_contDiffOn hτ
  have hHere : EqOn (actualRelativePhaseDefect D a)
      (extDerivWithin (fun y↦actualMarkedOneForm (τ y)) (D∩W)) (D∩W) := by
    intro y hy
    rw [actualMarkedOneForm_extDerivWithin τ (D∩W) y (hUnique y hy)
      ((hτ y hy).differentiableWithinAt (by simp)),hDτ y hy]
    rfl
  have hDense : D⊆closure (interior D) := by
    rw [hD.closure_interior_eq_closure_of_nonempty_interior hInt]
    exact subset_closure
  have hxCl : x∈closure (interior (D∩W)) := by
    rw [interior_inter,hW.interior_eq,inter_comm]
    exact hW.inter_closure ⟨hxW,hDense hx.1⟩
  calc
    extDerivWithin (actualRelativePhaseDefect D a) D x =
        extDerivWithin (actualRelativePhaseDefect D a) (D∩W) x := by
      simp only [extDerivWithin,fderivWithin_inter (hW.mem_nhds hxW)]
    _ = extDerivWithin (extDerivWithin (fun y↦actualMarkedOneForm (τ y)) (D∩W)) (D∩W) x :=
      extDerivWithin_congr' hHere hxDW
    _ = 0 := extDerivWithin_extDerivWithin_apply (hForm x hxDW) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      change ((2:ℕ∞):ℕ∞ω)≤((⊤:ℕ∞):ℕ∞ω)
      exact WithTop.coe_le_coe.mpr le_top) hUnique hxCl hxDW

section Glue
variable {J : Type}
variable (D : Set (K→ℝ)) (U : J→Set (K→ℝ))
  (b : J→(K→ℝ)→K→Circle) (g : J→J→(K→ℝ)→K→Circle)
variable (hD : Convex ℝ D) (hInt : (interior D).Nonempty) (hU : ∀ i,IsOpen (U i))
variable (hb : ∀ i k,ContDiffOn ℝ ∞ (fun x=>(b i x k:ℂ)) (D∩U i))
variable (hg : ∀ i j k,ContDiffOn ℝ ∞ (fun x=>(g i j x k:ℂ)) (D∩(U i∩U j)))
variable (hCob : ∀ i j x,x∈D∩(U i∩U j)→∀ k,b j x k=g i j x k*b i x k)
variable (hSym : ∀ i j x,x∈D∩(U i∩U j)→∀ u v : K→ℝ,
    cornerDot v (actualMarkedPhaseLog D (g i j) x u)=cornerDot u (actualMarkedPhaseLog D (g i j) x v))

include hD hInt hU hb hg hCob hSym in
/-- True symmetric transition logarithms imply exact agreement of
the forms, using the branch-free multiplicative product rule. -/
theorem actualRelativePhaseDefect_overlap (i j : J) (x : V) (hx : x∈D∩(U i∩U j)) :
    actualRelativePhaseDefect D (b i) x=actualRelativePhaseDefect D (b j) x := by
  have hbi : ∀ k,ContDiffOn ℝ ∞ (fun y=>(b i y k:ℂ)) (D∩(U i∩U j)) :=
    fun k↦(hb i k).mono fun _ hy↦⟨hy.1,hy.2.1⟩
  have hAdd := actualMarkedPhaseLog_eq_add D (U i∩U j) (uniqueDiffOn_convex hD hInt)
    ((hU i).inter (hU j)) (g i j) (b i) (b j) (hg i j) hbi (hCob i j) x hx
  have hZ := (actualMarkedPhaseCurvature_zero_iff (actualMarkedPhaseLog D (g i j) x)).mpr (hSym i j x hx)
  simp only [actualRelativePhaseDefect,hAdd,map_add,hZ,zero_add]

include hD hInt hU hb hg hCob hSym in
/-- The actual local gauge defects glue on the original relative
base to one genuine smooth closed native two-form. No extension
across a wall or global additive branch is assumed. -/
theorem exists_actualGlobalRelativePhaseDefect (hCover : ∀ x∈D,∃ i,x∈U i) :
    ∃ β : V→A₂,ContDiffOn ℝ ∞ β D ∧ (∀x∈D,extDerivWithin β D x=0) ∧
      (∀ i,EqOn β (actualRelativePhaseDefect D (b i)) (D∩U i)) := by
  classical
  let pick := fun x (hx : x∈D)↦Classical.choose (hCover x hx)
  let β : V→A₂ := fun x↦if hx:x∈D then actualRelativePhaseDefect D (b (pick x hx)) x else 0
  have hLocal (i : J) : EqOn β (actualRelativePhaseDefect D (b i)) (D∩U i) := by
    intro x hx
    rw [show β x=actualRelativePhaseDefect D (b (pick x hx.1)) x from dif_pos hx.1]
    exact actualRelativePhaseDefect_overlap D U b g hD hInt hU hb hg hCob hSym (pick x hx.1) i x
      ⟨hx.1,Classical.choose_spec (hCover x hx.1),hx.2⟩
  have hGerm (i : J) (x : V) (hx : x∈D∩U i) :
      β=ᶠ[𝓝[D] x] actualRelativePhaseDefect D (b i) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((hU i).mem_nhds hx.2)]
      with y hyD hyU
    exact hLocal i ⟨hyD,hyU⟩
  refine ⟨β,?_,?_,hLocal⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hCover x hx
    have hC := actualRelativePhaseDefect_smooth D (U i) (uniqueDiffOn_convex hD hInt)
      (hU i) (b i) (hb i) x ⟨hx,hi⟩
    exact ((contDiffWithinAt_inter ((hU i).mem_nhds hi)).mp hC).congr_of_eventuallyEq_of_mem
      (hGerm i x ⟨hx,hi⟩) hx
  · intro x hx
    obtain ⟨i,hi⟩ := hCover x hx
    rw [(hGerm i x ⟨hx,hi⟩).extDerivWithin_eq_of_mem hx]
    exact actualRelativePhaseDefect_closed D (U i) hD hInt (hU i) (b i) (hb i) x ⟨hx,hi⟩

end Glue
end CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
