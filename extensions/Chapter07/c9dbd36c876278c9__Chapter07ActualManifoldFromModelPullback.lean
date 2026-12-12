import CannasHarness.Chapter07ActualModelFromManifoldPullback

/-! The opposite actual pullback: an ambient relative family over an
open neighborhood descends along a genuine smooth embedding. Spatial
d-pullback and exact identity along the retraction are both proven. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualManifoldFromModelPullback
open Ch06AlternatingPullbackSmooth Ch07ActualModelFromManifoldPullback
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ,F) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "A" k => (E [⋀^Fin k]→L[ℝ] ℝ)
variable {k : ℕ}

def manifoldPullback (e : M→E) (α : E→A k) : Form F M k :=
  Form.pullback (F:=E) e (show Form E E k from α)

theorem embedding_chartMap_smooth {e : M→E} (he : ContMDiff IF IE ∞ e) (p : M) :
    ContDiffOn ℝ ∞ (e ∘ (chartAt F p).symm) (chartAt F p).target :=
  (he.comp_contMDiffOn (contMDiffOn_chart_symm (I:=IF) (x:=p))).contDiffOn

theorem manifoldPullback_inChart {e : M→E} (he : ContMDiff IF IE ∞ e)
    (α : E→A k) (p : M) {y : F} (hy : y∈(chartAt F p).target) :
    (manifoldPullback (F:=F) e α).inChart p y =
      (α (e ((chartAt F p).symm y))).compContinuousLinearMap
        (fderiv ℝ (e ∘ (chartAt F p).symm) y) := by
  let c := chartAt F p
  have hD := mfderiv_comp y (he.mdifferentiableAt (x:=c.symm y) (by simp))
    ((mdifferentiable_chart (I:=IF) p).mdifferentiableAt_symm hy)
  rw [mfderiv_eq_fderiv] at hD
  apply ContinuousAlternatingMap.ext
  intro v
  change α (e (c.symm y)) (fun i=>mfderiv IF IE e (c.symm y)
    (mfderiv IF IF c.symm y (v i))) =
    α (e (c.symm y)) (fun i=>fderiv ℝ (e ∘ c.symm) y (v i))
  rw [hD]
  rfl

/-- Pullback of the exact original chart d-identity. The coefficients
need only be smooth ON the true ambient open neighborhood. -/
theorem manifoldPullback_exterior {e : M→E} (he : ContMDiff IF IE ∞ e)
    {V : Set E} (hV : IsOpen V) (hEV : range e⊆V) (α : E→A k)
    (hα : ContDiffOn ℝ ∞ α V) (β : E→A (k+1))
    (hEq : ∀ y∈V,extDeriv α y=β y) :
    (manifoldPullback (F:=F) e β).IsExteriorDerivative (manifoldPullback (F:=F) e α) := by
  intro p y hy
  let c := chartAt F p
  let g : F→E := e ∘ c.symm
  have hgy : g y∈V := hEV ⟨c.symm y,rfl⟩
  have hg : ContDiffAt ℝ ∞ g y :=
    (embedding_chartMap_smooth he p).contDiffAt (c.open_target.mem_nhds hy)
  have hαg : DifferentiableAt ℝ α (g y) :=
    (hα.contDiffAt (hV.mem_nhds hgy)).differentiableAt (by simp)
  let C := fun z=>(α (g z)).compContinuousLinearMap (fderiv ℝ g z)
  have hC : EqOn ((manifoldPullback (F:=F) e α).inChart p) C c.target :=
    fun _ hz=>manifoldPullback_inChart he α p hz
  have hg2 : ContDiffAt ℝ 2 g y := hg.of_le (by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  have hD := extDeriv_pullback hαg hg2 (by simp)
  rw [hEq (g y) hgy] at hD
  rw [manifoldPullback_inChart he β p hy,extDerivWithin_congr' hC hy]
  unfold extDerivWithin
  rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
  exact hD.symm

omit [IsManifold 𝓘(ℝ,F) ∞ M] in
/-- Pulling back from the ordinary model after a true retraction is the
identity on original native tensors, not just pointwise equality of base
maps. The required native tangent endomorphism is derived by chain rule. -/
theorem manifold_modelPullback_retraction {e : M→E} (he : ContMDiff IF IE ∞ e)
    {r : E→M} {W : Set E} (hW : IsOpen W) (hEW : range e⊆W)
    (hr : ContMDiffOn IE IF ∞ r W) (hrl : ∀ p,r (e p)=p) (β : Form F M k) :
    manifoldPullback (F:=F) e (modelPullback r β)=β := by
  funext p
  have h := mfderiv_comp p
    ((hr.contMDiffAt (hW.mem_nhds (hEW ⟨p,rfl⟩))).mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))
  have heq : r ∘ e = id := funext hrl
  rw [heq,mfderiv_id] at h
  apply ContinuousAlternatingMap.ext
  intro vs
  change β (r (e p)) (fun i=>mfderiv IE IF r (e p) (mfderiv IF IE e p (vs i)))=β p vs
  rw [hrl p]
  apply congrArg (β p)
  funext i
  exact (congrArg (fun C : F→L[ℝ]F=>C (vs i)) h).symm

variable [FiniteDimensional ℝ F]

/-- The model-to-manifold pullback is jointly C∞ on the actual time
set even when the model coefficient is not supplied off that set. -/
theorem manifoldPullback_family_smooth {e : M→E} (he : ContMDiff IF IE ∞ e)
    {V : Set E} (hEV : range e⊆V) {s : Set ℝ}
    (α : ℝ×E→A k) (hα : ContDiffOn ℝ ∞ α (s×ˢV)) :
    Form.IsSmoothFamily (fun t=>manifoldPullback (F:=F) e (fun z=>α (t,z))) s := by
  intro p
  let c := chartAt F p
  let g : F→E := e ∘ c.symm
  have hg : ContDiffOn ℝ ∞ g c.target := embedding_chartMap_smooth he p
  have hPair : ContDiffOn ℝ ∞ (fun z : ℝ×F=>(z.1,g z.2)) (s×ˢc.target) :=
    contDiff_fst.contDiffOn.prodMk (hg.comp contDiff_snd.contDiffOn (fun _ h=>h.2))
  have hAg : ContDiffOn ℝ ∞ (fun z : ℝ×F=>α (z.1,g z.2)) (s×ˢc.target) :=
    hα.comp hPair (fun z h=>⟨h.1,hEV ⟨c.symm z.2,rfl⟩⟩)
  have hDg : ContDiffOn ℝ ∞ (fun z : ℝ×F=>fderiv ℝ g z.2) (s×ˢc.target) :=
    (hg.fderiv_of_isOpen c.open_target (by rw [ENat.coe_top_add_one])).comp
      contDiff_snd.contDiffOn (fun _ h=>h.2)
  exact (tensor_pullback_smoothOn k _ _ hAg hDg).congr
    (fun _ h=>manifoldPullback_inChart he _ p h.2)

#print axioms manifoldPullback_inChart
#print axioms manifoldPullback_exterior
#print axioms manifold_modelPullback_retraction
#print axioms manifoldPullback_family_smooth
end CannasHarness.Smooth.Ch07ActualManifoldFromModelPullback
