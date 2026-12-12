import CannasHarness.Chapter28ActualLeftCoframeSmooth

/-! Actual native scalar one-forms on ORIGINAL G times a genuine
normed parameter space, obtained by pairing a coefficient with the
constructed original-group coframe. The chart formula and all-chart
smoothness are proved, not supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28ActualLeftCoframeSmooth
variable {D G S : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IS" => 𝓘(ℝ,S)
local notation "V" => D×S
local notation "IV" => 𝓘(ℝ,V)

/-- SAME actual product atlas, only re-exposing the definitional
ModelProd tag for the archived native self-model Form interface. -/
@[implicit_reducible]
def nativeProductChartedSpace : ChartedSpace (D×S) (G×S) :=
  inferInstanceAs (ChartedSpace (ModelProd D S) (G×S))
local instance (priority := 100) productCharts : ChartedSpace (D×S) (G×S) := nativeProductChartedSpace

/-- Genuine native one-form alpha_(g,s)(xi,u)=m(s)(theta_g xi) on
original G times S. It is not an additive replacement or a supplied
one-form witness. -/
def nativeProductLeftPotential (m : S → D →L[ℝ] ℝ) : Form (D×S) (G×S) 1 :=
  fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (D×S) ℝ (0 : Fin 1)
    (((m z.2).comp (nativeLeftCoframe (D := D) z.1)).comp (ContinuousLinearMap.fst ℝ D S))

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Literal evaluation of the constructed actual native one-form. -/
theorem nativeProductLeftPotential_apply (m : S → D →L[ℝ] ℝ) (z : G×S) (u : D×S) :
    nativeProductLeftPotential m z ![u] = m z.2 (nativeLeftCoframe (D := D) z.1 u.1) := rfl

/-- Exact inverse-product-chart coefficient formula, including the
actual original-group derivative, not a claimed smooth trivialization. -/
theorem nativeProductLeftPotential_chart (m : S → D →L[ℝ] ℝ) (z₀ : G×S) (y : D×S)
    (hy : y ∈ (chartAt (D×S) z₀).target) :
    Form.inChart (nativeProductLeftPotential m) z₀ y =
      ContinuousAlternatingMap.ofSubsingleton ℝ (D×S) ℝ (0 : Fin 1)
        (((m y.2).comp (nativeLeftCoframeCoefficients z₀.1 y.1)).comp
          (ContinuousLinearMap.fst ℝ D S)) := by
  let c := chartAt D z₀.1
  have hy₁ : y.1 ∈ c.target := hy.1
  have hc : MDifferentiableAt ID ID c.symm y.1 :=
    ((contMDiffOn_chart_symm (I := ID) (n := ∞) y.1 hy₁).contMDiffAt
      (c.open_target.mem_nhds hy₁)).mdifferentiableAt (by simp)
  have hFst : MDifferentiableAt IV ID (Prod.fst : V → D) y :=
    (ContinuousLinearMap.fst ℝ D S).differentiableAt.mdifferentiableAt
  have hSnd : MDifferentiableAt IV IS (Prod.snd : V → S) y :=
    (ContinuousLinearMap.snd ℝ D S).differentiableAt.mdifferentiableAt
  have hGroup := hc.comp y hFst
  have hGJet := mfderiv_comp y hc hFst
  have hFstJet : (mfderiv IV ID (Prod.fst : V → D) y : V →L[ℝ] D) = ContinuousLinearMap.fst ℝ D S := by
    change (mfderiv IV ID (ContinuousLinearMap.fst ℝ D S) y : V →L[ℝ] D) = _
    rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  have hSndJet : (mfderiv IV IS (Prod.snd : V → S) y : V →L[ℝ] S) = ContinuousLinearMap.snd ℝ D S := by
    change (mfderiv IV IS (ContinuousLinearMap.snd ℝ D S) y : V →L[ℝ] S) = _
    rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  change (mfderiv IV ID (c.symm ∘ Prod.fst) y : V →L[ℝ] D) =
    (mfderiv ID ID c.symm y.1).comp (mfderiv IV ID (Prod.fst : V → D) y) at hGJet
  rw [hFstJet] at hGJet
  have hInv := mfderiv_prodMk hGroup hSnd
  change (mfderiv IV IV (chartAt (D×S) z₀).symm y : V →L[ℝ] V) =
    (mfderiv IV ID (c.symm ∘ Prod.fst) y).prod (mfderiv IV IS (Prod.snd : V → S) y) at hInv
  rw [hGJet,hSndJet] at hInv
  apply ContinuousAlternatingMap.ext
  intro v
  have hEval : Form.inChart (nativeProductLeftPotential m) z₀ y v =
      m (((chartAt (D×S) z₀).symm y).2)
        (nativeLeftCoframe (D := D) (((chartAt (D×S) z₀).symm y).1)
          ((mfderiv IV IV (chartAt (D×S) z₀).symm y (v 0)).1)) := rfl
  have hEvalR : (ContinuousAlternatingMap.ofSubsingleton ℝ (D×S) ℝ (0 : Fin 1)
      (((m y.2).comp (nativeLeftCoframeCoefficients z₀.1 y.1)).comp
        (ContinuousLinearMap.fst ℝ D S))) v =
      m y.2 (nativeLeftCoframe (D := D) (c.symm y.1) (mfderiv ID ID c.symm y.1 (v 0).1)) := rfl
  rw [hEval,hEvalR]
  have hFirst : ((chartAt (D×S) z₀).symm y).1 = c.symm y.1 := rfl
  have hSecond : ((chartAt (D×S) z₀).symm y).2 = y.2 := by
    change (chartAt S z₀.2).symm y.2 = y.2
    rw [chartAt_self_eq]
    rfl
  rw [hFirst,hSecond]
  have hv := congrArg (fun L : V →L[ℝ] V ↦ (L (v 0)).1) hInv
  exact congrArg (fun u : D ↦ m y.2 (nativeLeftCoframe (D := D) (c.symm y.1) u)) hv

/-- Genuine all-chart C∞ of the actual native product potential, using
only the coefficient's actual smoothness and the proved original-group
coframe regularity. No smooth form is supplied as a premise. -/
theorem nativeProductLeftPotential_smooth (m : S → D →L[ℝ] ℝ) (hm : ContDiff ℝ ∞ m) :
    Form.IsSmooth (nativeProductLeftPotential (G := G) m) := by
  intro z₀
  let U := (chartAt (D×S) z₀).target
  have hM : ContDiffOn ℝ ∞ (fun y : D×S ↦ m y.2) U := hm.comp_contDiffOn contDiffOn_snd
  have hT : ContDiffOn ℝ ∞ (fun y : D×S ↦ nativeLeftCoframeCoefficients z₀.1 y.1) U :=
    (nativeLeftCoframeCoefficients_smooth z₀.1).comp contDiffOn_fst (fun _ hy ↦ hy.1)
  have hL := (hM.clm_comp hT).clm_comp
    (show ContDiffOn ℝ ∞ (fun _ : V ↦ ContinuousLinearMap.fst ℝ D S) U from contDiffOn_const)
  let A := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)
  have hSmooth := A.toContinuousLinearEquiv.contDiff.comp_contDiffOn hL
  apply hSmooth.congr
  intro y hy
  exact nativeProductLeftPotential_chart m z₀ y hy

end CannasHarness.Chapter28NativeProductCoframePotential
