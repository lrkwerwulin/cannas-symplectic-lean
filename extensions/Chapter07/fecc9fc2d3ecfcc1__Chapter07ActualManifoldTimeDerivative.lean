import CannasHarness.Chapter07ActualRelativeTimeDerivative
import CannasHarness.CodexAIGCSelectedStatements

/-! The actual native derivative of a relative-time manifold form and
its exterior derivative commute, including endpoints. No extension of
the original family outside the given relative parameter set is used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualManifoldTimeDerivative
open Chapter07ActualRelativeTimeDerivative
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
local notation "IF" => 𝓘(ℝ,F)
local notation "Alt" k => (F [⋀^Fin k]→L[ℝ]ℝ)
variable {k : ℕ}

def manifoldTimeDerivative (s : Set ℝ) (A : ℝ→Form F M k) (t : ℝ) : Form F M k :=
  fun p=>show Alt k from derivWithin (fun a=>(show Alt k from A a p)) s t

/-- At the original chart's own center the tensor identification really is
the identity. It is not an assumed smooth trivialization. -/
theorem inChart_self_eval (A : Form F M k) (p : M) :
    A.inChart p (chartAt F p p)=(show Alt k from A p) := by
  let c := chartAt F p
  have h := mfderivWithin_range_extChartAt_symm (I:=IF) (x:=p)
  rw [show range (IF : F→F)=univ by simp,mfderivWithin_univ] at h
  change mfderiv IF IF c.symm (c p)=ContinuousLinearMap.id ℝ F at h
  apply ContinuousAlternatingMap.ext
  intro v
  change A (c.symm (c p)) (fun j=>mfderiv IF IF c.symm (c p) (v j))=A p v
  rw [c.left_inv (mem_chart_source F p),h]
  rfl

theorem native_timeSlice_differentiable {s : Set ℝ} {A : ℝ→Form F M k}
    (hA : Form.IsSmoothFamily A s) {t : ℝ} (ht : t∈s) (p : M) :
    DifferentiableWithinAt ℝ (fun u=>(show Alt k from A u p)) s t := by
  let c:=chartAt F p
  have hy : c p∈c.target := c.map_source (mem_chart_source F p)
  let a : ℝ×F→Alt k := fun z=>(A z.1).inChart p z.2
  have h := hasDerivWithinAt_timeSlice
    ((hA p (t,c p) ⟨ht,hy⟩).differentiableWithinAt (by simp)) hy
  have e : (fun u=>a (u,c p))=(fun u=>(show Alt k from A u p)) :=
    funext fun u=>inChart_self_eval (A u) p
  change HasDerivWithinAt (fun u=>a (u,c p)) _ s t at h
  rw [e] at h
  exact h.differentiableWithinAt

/-- Native time differentiation is literally time differentiation in
the original coefficient chart. The coordinate tangent pullback is
a fixed bounded linear map independent of the time. -/
theorem manifoldTimeDerivative_inChart {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {A : ℝ→Form F M k} (hA : Form.IsSmoothFamily A s)
    {t : ℝ} (ht : t∈s) (p : M) (y : F) :
    (manifoldTimeDerivative s A t).inChart p y =
      derivWithin (fun u=>(A u).inChart p y) s t := by
  let c := chartAt F p
  let C : (Alt k)→L[ℝ](Alt k) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (show F→L[ℝ]F from mfderiv IF IF c.symm y)
  let g : ℝ→(Alt k) := fun u=>A u (c.symm y)
  have hD : DifferentiableWithinAt ℝ g s t := native_timeSlice_differentiable hA ht (c.symm y)
  have hCL := ContinuousLinearMap.hasFDerivAt (x:=g t) C
  have h := (HasFDerivAt.comp_hasDerivWithinAt t hCL hD.hasDerivWithinAt).derivWithin (hs t ht)
  exact h.symm

theorem manifoldTimeDerivative_smoothFamily {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (A : ℝ→Form F M k) (hA : Form.IsSmoothFamily A s) :
    Form.IsSmoothFamily (manifoldTimeDerivative s A) s := by
  intro p
  have h := derivWithin_timeSlice_smooth hs (chartAt F p).open_target (hA p)
  exact h.congr (fun z hz=>manifoldTimeDerivative_inChart hs hA hz.1 p z.2)

/-- The primitivity identity is differentiated in time using exactly the
real products of the original charts, not a fixed arbitrary tubular model. -/
theorem manifoldTimeDerivative_exterior {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hsc : s⊆closure (interior s)) {A : ℝ→Form F M k} {B : ℝ→Form F M (k+1)}
    (hA : Form.IsSmoothFamily A s) (hB : Form.IsSmoothFamily B s)
    (hEq : ∀t∈s,(B t).IsExteriorDerivative (A t)) {t : ℝ} (ht : t∈s) :
    (manifoldTimeDerivative s B t).IsExteriorDerivative (manifoldTimeDerivative s A t) := by
  intro p y hy
  let c := chartAt F p
  let U := c.target
  let a : ℝ×F→Alt k := fun z=>(A z.1).inChart p z.2
  let b : ℝ×F→Alt (k+1) := fun z=>(B z.1).inChart p z.2
  have hb : ∀u∈s,b (u,y)=extDeriv (fun x=>a (u,x)) y := by
    intro u hu
    change (B u).inChart p y=_
    rw [hEq u hu p y hy]
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
  have hd := derivWithin_congr hb (hb t ht)
  have hc := derivWithin_timeSlice_extDeriv_commute hs hsc c.open_target (hA p) ht hy
  have hθ : (fun x=>derivWithin (fun u=>a (u,x)) s t) =ᶠ[𝓝 y]
      (manifoldTimeDerivative s A t).inChart p := by
    filter_upwards [c.open_target.mem_nhds hy] with x _
    exact (manifoldTimeDerivative_inChart hs hA ht p x).symm
  calc
    (manifoldTimeDerivative s B t).inChart p y = derivWithin (fun u=>b (u,y)) s t :=
      manifoldTimeDerivative_inChart hs hB ht p y
    _ = derivWithin (fun u=>extDeriv (fun x=>a (u,x)) y) s t := hd
    _ = extDeriv (fun x=>derivWithin (fun u=>a (u,x)) s t) y := hc
    _ = extDerivWithin ((manifoldTimeDerivative s A t).inChart p) U y := by
      rw [hθ.extDeriv_eq]
      unfold extDerivWithin extDeriv
      rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]

/-- Original closed interval, not an interior-only corollary. -/
theorem manifoldTimeDerivative_exterior_timeInterval
    {A : ℝ→Form F M k} {B : ℝ→Form F M (k+1)}
    (hA : Form.IsSmoothFamily A timeInterval) (hB : Form.IsSmoothFamily B timeInterval)
    (hEq : ∀t∈timeInterval,(B t).IsExteriorDerivative (A t)) {t : ℝ} (ht : t∈timeInterval) :
    (manifoldTimeDerivative timeInterval B t).IsExteriorDerivative
      (manifoldTimeDerivative timeInterval A t) := by
  have hu : (interior timeInterval).Nonempty := by
    rw [timeInterval,interior_Icc]
    exact ⟨1/2,by norm_num⟩
  have hD : UniqueDiffOn ℝ timeInterval := uniqueDiffOn_convex (convex_Icc 0 1) hu
  have hCl : timeInterval⊆closure (interior timeInterval) := by
    rw [timeInterval,closure_interior_Icc zero_ne_one]
  exact manifoldTimeDerivative_exterior hD hCl hA hB hEq ht

omit [IsManifold 𝓘(ℝ,F) ∞ M] in
/-- Frozen reference tensor has exactly zero time derivative even at
the time endpoints. No local extension of that original data is used. -/
theorem manifoldTimeDerivative_sub_const {s : Set ℝ}
    (w : ℝ→Form F M k) (B : Form F M k) (t : ℝ) :
    manifoldTimeDerivative s (fun u=>w u-B) t=manifoldTimeDerivative s w t := by
  funext p
  change derivWithin (fun u=> (show Alt k from w u p)-(show Alt k from B p)) s t =
    derivWithin (fun u=> (show Alt k from w u p)) s t
  exact derivWithin_sub_const _

/-- If the original joint primitive solves dαₜ=ωₜ−ω₀, its actual
within-time derivative solves dζₜ=∂ₜωₜ in every chart, at both endpoints
as well as in the interior. This is the exact Moser forcing term. -/
theorem manifoldTimeDerivative_of_constant_deRham_primitive
    (w : ℝ→Form F M 2) (A : ℝ→Form F M 1)
    (hw : Form.IsSmoothFamily w timeInterval) (hA : Form.IsSmoothFamily A timeInterval)
    (hEq : ∀ t∈timeInterval,(w t-w 0).IsExteriorDerivative (A t))
    {t : ℝ} (ht : t∈timeInterval) :
    (manifoldTimeDerivative timeInterval w t).IsExteriorDerivative
      (manifoldTimeDerivative timeInterval A t) := by
  let B : ℝ→Form F M 2 := fun u=>w u-w 0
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
  have h := manifoldTimeDerivative_exterior_timeInterval hA hB hEq ht
  change (manifoldTimeDerivative timeInterval (fun u=>w u-w 0) t).IsExteriorDerivative _ at h
  rw [manifoldTimeDerivative_sub_const] at h
  exact h

#print axioms inChart_self_eval
#print axioms manifoldTimeDerivative_inChart
#print axioms manifoldTimeDerivative_smoothFamily
#print axioms manifoldTimeDerivative_exterior
#print axioms manifoldTimeDerivative_exterior_timeInterval
#print axioms manifoldTimeDerivative_of_constant_deRham_primitive
end CannasHarness.Smooth.Ch07ActualManifoldTimeDerivative
