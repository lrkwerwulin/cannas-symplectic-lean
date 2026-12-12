import CannasHarness.Chapter07ActualManifoldFromModelPullback
import CannasHarness.Chapter07ActualCompactAmbientSmoothPrimitive
import CannasHarness.Chapter07ActualCompactWhitneyRetraction

/-! Smooth primitive selection on the actual compact manifold, without
a supplied atlas, good cover, auxiliary embedding, retraction, or
smooth dependence of the pointwise primitives. This is the selection
step of Cannas da Silva Thm 7.3, not the full Moser isotopy. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualCompactManifoldPrimitive
open Ch07ActualManifoldFromModelPullback Ch07ActualModelFromManifoldPullback
open Chapter07ActualCompactAmbientSmoothPrimitive Chapter07ActualCompactWhitneyRetraction
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ,F) ∞ M] [T2Space M] [CompactSpace M]

/-- One jointly C∞ native primitive for an actual pointwise exact family
of smooth two-forms over the original compact manifold and parameter set.
The empty manifold is included, with no assumed ambient data at all. -/
theorem exists_actual_compact_manifold_smooth_primitive
    (s : Set ℝ) (hs : IsClosed s) (hCs : Convex ℝ s) (hIs : (interior s).Nonempty)
    (B : ℝ→Form F M 2) (hB : Form.IsSmoothFamily B s)
    (hExact : ∀ t∈s,∃ α : Form F M 1,α.IsSmooth∧(B t).IsExteriorDerivative α) :
    ∃ α : ℝ→Form F M 1,Form.IsSmoothFamily α s∧∀t∈s,(B t).IsExteriorDerivative (α t) := by
  by_cases hM : Nonempty M
  · letI : Nonempty M := hM
    obtain ⟨n,e,W,r,he,_,_,hW,hEW,hr,hrl,_⟩ :=
      exists_actual_compact_whitney_retraction (F:=F) (M:=M)
    let E := EuclideanSpace ℝ (Fin n)
    let G : ℝ×E→(E [⋀^Fin 2]→L[ℝ]ℝ) := fun z=>modelPullback r (B z.1) z.2
    have hG : ContDiffOn ℝ ∞ G (s×ˢW) := modelPullback_family_smooth hW hr B hB
    have hGe (t : ℝ) (ht : t∈s) : ∃ L : E→(E [⋀^Fin 1]→L[ℝ]ℝ),
        ContDiffOn ℝ ∞ L W ∧ ∀ y∈W,extDeriv L y=G (t,y) := by
      obtain ⟨a,ha,hdA⟩ := hExact t ht
      have hsa : Form.IsSmoothFamily (fun _ : ℝ=>a) s := by
        intro p
        exact (ha p).comp contDiff_snd.contDiffOn (fun _ h=>h.2)
      have hy := modelPullback_family_smooth hW hr (fun _=>a) hsa
      have hInsert : ContDiff ℝ ∞ (fun y : E=>(t,y)) := contDiff_const.prodMk contDiff_id
      refine ⟨modelPullback r a,hy.comp hInsert.contDiffOn ?_,?_⟩
      · intro x hx
        exact ⟨ht,hx⟩
      · intro y hyW
        exact modelPullback_exterior hW hr a (B t) ha hdA hyW
    have hK : IsCompact (range e) := isCompact_range he.continuous
    obtain ⟨V,hV,hEV,_,L,hL,hDL⟩ :=
      exists_actual_smooth_primitive_near_compact s hs hCs hIs (range e) W hK hW hEW G hG hGe
    refine ⟨fun t=>manifoldPullback (F:=F) e (fun y=>L (t,y)),manifoldPullback_family_smooth he hEV L hL,?_⟩
    intro t ht
    have hLt : ContDiffOn ℝ ∞ (fun y=>L (t,y)) V :=
      hL.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)
    have h := manifoldPullback_exterior he hV hEV (fun y=>L (t,y)) hLt (fun y=>G (t,y)) (hDL t ht)
    change (manifoldPullback (F:=F) e (modelPullback r (B t))).IsExteriorDerivative _ at h
    rw [manifold_modelPullback_retraction he hW hEW hr hrl (B t)] at h
    exact h
  · let a : ℝ→Form F M 1 := fun _ p=>(hM ⟨p⟩).elim
    exact ⟨a,fun p=>(hM ⟨p⟩).elim,fun _ _ p=>(hM ⟨p⟩).elim⟩

/-- Literal de Rham-class assumption of Moser's Theorem 7.3: from smooth
wₜ with [wₜ]=[w₀], obtain a single smooth primitive family for wₜ−w₀
on the original CLOSED [0,1], including both endpoints. -/
theorem exists_actual_smooth_primitive_of_constant_deRham
    (w : ℝ→Form F M 2) (hw : Form.IsSmoothFamily w timeInterval)
    (hClass : ∀ t∈timeInterval,Form.Cohomologous (k:=1) (w t) (w 0)) :
    ∃ α : ℝ→Form F M 1,Form.IsSmoothFamily α timeInterval ∧
      ∀ t∈timeInterval,(w t-w 0).IsExteriorDerivative (α t) := by
  let B : ℝ→Form F M 2 := fun t=>w t-w 0
  have ht0 : (0 : ℝ)∈timeInterval := by norm_num [timeInterval]
  have hB : Form.IsSmoothFamily B timeInterval := by
    intro p
    have h₀ : ContDiffOn ℝ ∞ (fun z : ℝ×F=>(w 0).inChart p z.2)
        (timeInterval×ˢ(chartAt F p).target) :=
      (hw p).comp (contDiff_const.prodMk contDiff_snd).contDiffOn (fun _ h=>⟨ht0,h.2⟩)
    refine ((hw p).sub h₀).congr ?_
    intro z _
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  exact exists_actual_compact_manifold_smooth_primitive timeInterval isClosed_Icc
    (convex_Icc 0 1) (by
      rw [timeInterval,interior_Icc]
      exact ⟨1/2,by norm_num⟩) B hB hClass

#print axioms exists_actual_compact_manifold_smooth_primitive
#print axioms exists_actual_smooth_primitive_of_constant_deRham
end CannasHarness.Smooth.Ch07ActualCompactManifoldPrimitive
