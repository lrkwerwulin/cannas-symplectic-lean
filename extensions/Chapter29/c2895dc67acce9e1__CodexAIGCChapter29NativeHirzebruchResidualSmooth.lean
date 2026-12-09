import CannasHarness.CodexAIGCChapter29NativeHirzebruchResidualAction

/-! Genuine smooth residual action and moment functions on the
global quotient via its already certified representative charts. -/

set_option autoImplicit false
set_option maxHeartbeats 975000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfComplexMul
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "Iₜ" => 𝓘(ℝ,HirzLieModel)
local notation "Iₐ" => 𝓘(ℝ,HirzAmbient)
local notation "Iℂ" => 𝓘(ℝ,ℂ)

theorem hirzResidualScale_contMDiff :
    ContMDiff ((Iₜ).prod Iₐ) Iₐ ∞ (fun z : HirzTorus × HirzAmbient ↦ hirzResidualScale z.1 z.2) := by
  rw [hirzLie_model_prod]
  let I := ((𝓡 1).prod (𝓡 1)).prod Iₐ
  have h₁ : ContMDiff I Iℂ ∞ (fun z : HirzTorus × HirzAmbient ↦ (z.1.1:ℂ)) :=
    hirzCircleCoe_contMDiff.comp (contMDiff_fst.comp contMDiff_fst)
  have h₂ : ContMDiff I Iℂ ∞ (fun z : HirzTorus × HirzAmbient ↦ (z.1.2:ℂ)) :=
    hirzCircleCoe_contMDiff.comp (contMDiff_snd.comp contMDiff_fst)
  have hU (i : Fin 2) : ContMDiff I Iℂ ∞ (fun x : HirzTorus × HirzAmbient ↦ x.2.1 i) :=
    (firstCoord i).contDiff.contMDiff.comp contMDiff_snd
  have hV (i : Fin 2) : ContMDiff I Iℂ ∞ (fun x : HirzTorus × HirzAmbient ↦ x.2.2 i) :=
    (secondCoord i).contDiff.contMDiff.comp contMDiff_snd
  have hA : ContMDiff I 𝓘(ℝ,HirzPair) ∞
      (fun x : HirzTorus × HirzAmbient ↦ (hirzResidualScale x.1 x.2).1) := by
    apply contMDiff_pi_space.2
    intro i
    fin_cases i
    · exact h₂.mul (hU 0)
    · exact hU 1
  have hB : ContMDiff I 𝓘(ℝ,HirzPair) ∞
      (fun x : HirzTorus × HirzAmbient ↦ (hirzResidualScale x.1 x.2).2) := by
    apply contMDiff_pi_space.2
    intro i
    fin_cases i
    · exact h₁.mul (hV 0)
    · exact hV 1
  exact hA.prodMk_space hB

theorem hirzResidual_on_pivot_contMDiff (n : ℕ) (i j : Fin 2) :
    ContMDiff ((Iₜ).prod Iₚ) Iₚ ∞
      (fun z : HirzTorus × HirzPivotParams ↦ hirzResidualAction n z.1 (hirzPivotClass n i j z.2)) := by
  let q : HirzTorus × HirzPivotParams → HirzLevel n :=
    fun z ↦ hirzResidualLevel n z.1 (hirzPivotLevel n i j z.2)
  have hIn : ContMDiff ((Iₜ).prod Iₚ) ((Iₜ).prod Iₐ) ∞
      (fun z : HirzTorus × HirzPivotParams ↦ (z.1,(hirzPivotLevel n i j z.2).val)) :=
    contMDiff_fst.prodMk ((hirzPivotLevel_contMDiff n i j).comp contMDiff_snd)
  have hq : ContMDiff ((Iₜ).prod Iₚ) Iₐ ∞ (fun z ↦ (q z).val) :=
    hirzResidualScale_contMDiff.comp hIn
  exact hirzClass_contMDiff_of_ambient n q hq

theorem hirzResidualAction_contMDiff (n : ℕ) :
    ContMDiff ((Iₜ).prod Iₚ) Iₚ ∞
      (fun z : HirzTorus × HirzQuotient n ↦ hirzResidualAction n z.1 z.2) := by
  intro z
  obtain ⟨⟨i,j⟩,hz⟩ := hirzPivotCharts_cover n z.2
  let e := hirzPivotChart n i j
  let f : HirzTorus × HirzQuotient n → HirzTorus × HirzPivotParams := fun x ↦ (x.1,e x.2)
  have he : ContMDiffAt Iₚ Iₚ ∞ e z.2 :=
    (hirzPivotChart_contMDiffOn n i j _ hz).contMDiffAt (e.open_source.mem_nhds hz)
  have hf : ContMDiffAt ((Iₜ).prod Iₚ) ((Iₜ).prod Iₚ) ∞ f z :=
    contMDiffAt_fst.prodMk (he.comp z contMDiffAt_snd)
  have h := ((hirzResidual_on_pivot_contMDiff n i j).contMDiffAt (x := f z)).comp z hf
  apply h.congr_of_eventuallyEq
  have hNear : ∀ᶠ w : HirzTorus × HirzQuotient n in 𝓝 z,
      w.2 ∈ e.source := continuous_snd.continuousAt.eventually_mem (e.open_source.mem_nhds hz)
  filter_upwards [hNear] with w hw
  have hu := e.left_inv hw
  change (hirzPivotChart n i j).symm (e w.2) = _ at hu
  rw [hirzPivotChart_symm] at hu
  change hirzResidualAction n w.1 w.2 = hirzResidualAction n w.1 (hirzPivotClass n i j (e w.2))
  rw [hu]

def hirzResidualNativeAction (n : ℕ) :
    SmoothAction HirzLieModel HirzTorus HirzPivotParams (HirzQuotient n) where
  action := hirzResidualAction n
  one := hirzResidualAction_one n
  mul := hirzResidualAction_mul n
  smooth := hirzResidualAction_contMDiff n

def hirzResidualAmbientCoords (z : HirzAmbient) : ℝ × ℝ :=
  (Complex.normSq (z.2 0),Complex.normSq (z.1 0))

private theorem hirzNormSqCoordinate_contDiff (C : HirzAmbient →L[ℝ] ℂ) :
    ContDiff ℝ ∞ (fun z ↦ Complex.normSq (C z)) := by
  let r := Complex.reCLM.comp C
  let i := Complex.imCLM.comp C
  exact (r.contDiff.mul r.contDiff).add (i.contDiff.mul i.contDiff)

theorem hirzResidualAmbientCoords_contDiff : ContDiff ℝ ∞ hirzResidualAmbientCoords :=
  (hirzNormSqCoordinate_contDiff (secondCoord 0)).prodMk
    (hirzNormSqCoordinate_contDiff (firstCoord 0))

theorem hirzQuotientMoment_contMDiff (n : ℕ) :
    ContMDiff Iₚ 𝓘(ℝ,ℝ × ℝ) ∞ (hirzQuotientMoment n) := by
  intro p
  obtain ⟨⟨i,j⟩,hp⟩ := hirzPivotCharts_cover n p
  let e := hirzPivotChart n i j
  let f : HirzPivotParams → ℝ × ℝ := fun u ↦ hirzResidualAmbientCoords (hirzPivotLevel n i j u).val
  have hf : ContMDiff Iₚ 𝓘(ℝ,ℝ × ℝ) ∞ f :=
    hirzResidualAmbientCoords_contDiff.contMDiff.comp (hirzPivotLevel_contMDiff n i j)
  have he : ContMDiffAt Iₚ Iₚ ∞ e p :=
    (hirzPivotChart_contMDiffOn n i j _ hp).contMDiffAt (e.open_source.mem_nhds hp)
  apply ((hf.contMDiffAt (x := e p)).comp p he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  have h := e.left_inv hq
  change (hirzPivotChart n i j).symm (e q) = _ at h
  rw [hirzPivotChart_symm] at h
  change hirzQuotientMoment n q = f (e q)
  calc
    _ = hirzQuotientMoment n (hirzPivotClass n i j (e q)) := congrArg (hirzQuotientMoment n) h.symm
    _ = _ := rfl

theorem hirzQuotientMoment_residual_invariant (n : ℕ) (g : HirzTorus) (q : HirzQuotient n) :
    hirzQuotientMoment n (hirzResidualAction n g q) = hirzQuotientMoment n q := by
  induction q using Quotient.inductionOn with
  | _ z =>
    have h (a : Circle) (w : ℂ) : Complex.normSq ((a:ℂ)*w) = Complex.normSq w := by
      rw [Complex.normSq_mul,Circle.normSq_coe,one_mul]
    change (Complex.normSq ((g.1:ℂ)*z.val.2 0),Complex.normSq ((g.2:ℂ)*z.val.1 0)) = _
    rw [h,h]
    rfl

end CannasHarness.Delzant.Ch29Hirzebruch
