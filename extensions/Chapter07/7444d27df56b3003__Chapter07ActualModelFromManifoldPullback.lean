import CannasHarness.CodexAIGCSelectedStatements
import CannasHarness.Chapter06AlternatingPullbackSmooth

/-! Actual pullback from a native manifold to an open real model,
jointly over the original parameter set. Exterior naturality is proved
locally from the genuine chart identities and mathlib's model theorem. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualModelFromManifoldPullback
open Ch06AlternatingPullbackSmooth
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ,F) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "A" k => (E [⋀^Fin k]→L[ℝ] ℝ)
variable {k : ℕ}

def modelPullback (r : E→M) (β : Form F M k) : E→A k :=
  fun y=>show A k from Form.pullback (E:=E) r β y

def modelPullbackChartDomain (r : E→M) (W : Set E) (p : M) : Set E :=
  W∩r⁻¹'(chartAt F p).source

omit [IsManifold 𝓘(ℝ,F) ∞ M] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem modelPullbackChartDomain_open {r : E→M} {W : Set E} (hW : IsOpen W)
    (hr : ContinuousOn r W) (p : M) :
    IsOpen (modelPullbackChartDomain (F:=F) r W p) :=
  hr.isOpen_inter_preimage hW (chartAt F p).open_source

theorem modelPullback_chartMap_smooth {r : E→M} {W : Set E}
    (hr : ContMDiffOn IE IF ∞ r W) (p : M) :
    ContDiffOn ℝ ∞ ((chartAt F p) ∘ r) (modelPullbackChartDomain (F:=F) r W p) :=
  contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_chart (I:=IF) (x:=p)).comp
    (hr.mono inter_subset_left) (fun _ h=>h.2))

/-- The exact chart tensor relation has BOTH chain-rule factors and
uses the genuine inverse chart at the actual point. -/
theorem modelPullback_chart {r : E→M} {W : Set E} (hW : IsOpen W)
    (hr : ContMDiffOn IE IF ∞ r W) (β : Form F M k) (p : M)
    {y : E} (hy : y∈modelPullbackChartDomain (F:=F) r W p) :
    modelPullback r β y=(β.inChart p (chartAt F p (r y))).compContinuousLinearMap
      (fderiv ℝ ((chartAt F p) ∘ r) y) := by
  let c := chartAt F p
  let L : E→L[ℝ]F := mfderiv IE IF r y
  let B : F→L[ℝ]F := mfderiv IF IF c (r y)
  let D : F→L[ℝ]F := mfderiv IF IF c.symm (c (r y))
  have hc := mdifferentiable_chart (I:=IF) p
  have hd := mfderiv_comp y (hc.mdifferentiableAt hy.2)
    ((hr.contMDiffAt (hW.mem_nhds hy.1)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have hInv : D.comp B=ContinuousLinearMap.id ℝ F := hc.symm_comp_deriv hy.2
  have hpt : c.symm (c (r y))=r y := c.left_inv hy.2
  apply ContinuousAlternatingMap.ext
  intro vs
  change β (r y) (fun i=>L (vs i)) =
    β (c.symm (c (r y))) (fun i=>D (fderiv ℝ (c ∘ r) y (vs i)))
  rw [hpt,hd]
  apply congrArg (β (r y))
  funext i
  exact (congrArg (fun K : F→L[ℝ]F=>K (L (vs i))) hInv).symm

/-- No pre-supplied exterior naturality on the open retraction
domain. Pulling back an actual all-chart d-identity gives the literal
ambient exterior identity, without any off-domain smoothness. -/
theorem modelPullback_exterior {r : E→M} {W : Set E} (hW : IsOpen W)
    (hr : ContMDiffOn IE IF ∞ r W) (α : Form F M k) (β : Form F M (k+1))
    (hα : α.IsSmooth) (hEq : β.IsExteriorDerivative α) {y : E} (hy : y∈W) :
    extDeriv (modelPullback r α) y=modelPullback r β y := by
  let p := r y
  let U := modelPullbackChartDomain (F:=F) r W p
  let g : E→F := (chartAt F p) ∘ r
  have hU : IsOpen U := modelPullbackChartDomain_open (F:=F) hW hr.continuousOn p
  have hyU : y∈U := ⟨hy,mem_chart_source F p⟩
  have hgy : g y∈(chartAt F p).target := (chartAt F p).map_source hyU.2
  have hα' : DifferentiableAt ℝ (α.inChart p) (g y) :=
    ((hα p).contDiffAt ((chartAt F p).open_target.mem_nhds hgy)).differentiableAt (by simp)
  have hg : ContDiffAt ℝ ∞ g y :=
    (modelPullback_chartMap_smooth hr p).contDiffAt (hU.mem_nhds hyU)
  have hαEq : modelPullback r α =ᶠ[𝓝 y] fun z=>
      (α.inChart p (g z)).compContinuousLinearMap (fderiv ℝ g z) := by
    filter_upwards [hU.mem_nhds hyU] with z hz
    exact modelPullback_chart hW hr α p hz
  have hβEq : β.inChart p (g y)=extDeriv (α.inChart p) (g y) := by
    rw [hEq p (g y) hgy]
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds ((chartAt F p).open_target.mem_nhds hgy)]
  have hg2 : ContDiffAt ℝ 2 g y := hg.of_le (by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  rw [hαEq.extDeriv_eq,extDeriv_pullback hα' hg2 (by simp),←hβEq]
  exact (modelPullback_chart hW hr β p hyU).symm

variable [FiniteDimensional ℝ E]

/-- Actual smoothness of every-degree manifold pullback jointly at
the original parameter points, with no off-time smoothness hypothesis. -/
theorem modelPullback_family_smooth {r : E→M} {W : Set E} (hW : IsOpen W)
    (hr : ContMDiffOn IE IF ∞ r W) {s : Set ℝ}
    (β : ℝ→Form F M k) (hβ : Form.IsSmoothFamily β s) :
    ContDiffOn ℝ ∞ (fun z : ℝ×E=>modelPullback r (β z.1) z.2) (s×ˢW) := by
  intro z hz
  let p := r z.2
  let U := modelPullbackChartDomain (F:=F) r W p
  let c := chartAt F p
  let g : E→F := c ∘ r
  have hU : IsOpen U := modelPullbackChartDomain_open (F:=F) hW hr.continuousOn p
  have hzU : z.2∈U := ⟨hz.2,mem_chart_source F p⟩
  have hg : ContDiffOn ℝ ∞ g U := modelPullback_chartMap_smooth hr p
  have hx : ContDiffOn ℝ ∞ (fun b : ℝ×E=>(b.1,g b.2)) (s×ˢU) :=
    contDiff_fst.contDiffOn.prodMk (hg.comp contDiff_snd.contDiffOn (fun _ h=>h.2))
  have hA : ContDiffOn ℝ ∞ (fun b : ℝ×E=>(β b.1).inChart p (g b.2)) (s×ˢU) :=
    (hβ p).comp hx (fun _ h=>⟨h.1,c.map_source h.2.2⟩)
  have hG : ContDiffOn ℝ ∞ (fun b : ℝ×E=>fderiv ℝ g b.2) (s×ˢU) :=
    (hg.fderiv_of_isOpen hU (by rw [ENat.coe_top_add_one])).comp
      contDiff_snd.contDiffOn (fun _ h=>h.2)
  have hL := tensor_pullback_smoothOn k _ _ hA hG
  have hA' : ContDiffOn ℝ ∞ (fun b : ℝ×E=>modelPullback r (β b.1) b.2) (s×ˢU) :=
    hL.congr (fun _ h=>modelPullback_chart hW hr _ p h.2)
  apply (hA' z ⟨hz.1,hzU⟩).mono_of_mem_nhdsWithin
  have hNU : (univ×ˢU : Set (ℝ×E))∈𝓝[s×ˢW] z :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _,hzU⟩)
  filter_upwards [self_mem_nhdsWithin,hNU] with b hb hbu
  exact ⟨hb.1,hbu.2⟩

#print axioms modelPullback_chart
#print axioms modelPullback_exterior
#print axioms modelPullback_family_smooth
end CannasHarness.Smooth.Ch07ActualModelFromManifoldPullback
