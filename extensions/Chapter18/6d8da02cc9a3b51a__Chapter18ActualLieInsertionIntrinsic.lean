import CannasHarness.Chapter18ActualLieInsertionManifold

/-! §18.3 on the actual manifold. The same local family, its time velocity,
the manifold bracket and its full pullback of any form are used throughout. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

noncomputable section
open Set Filter ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff Manifold Topology

namespace CannasHarness.Ch18ActualLieInsertion

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE
local notation "IEP" => 𝓘(ℝ,ℝ × E)

omit [IsManifold IE ∞ M] in
def nativeInitialVelocity (ρ : ℝ × M → M) (q : M) : TangentSpace IE q :=
  mfderiv IR IE (fun t : ℝ => ρ (t,q)) 0 (1 : ℝ)

omit [IsManifold IE ∞ M] in
def nativePullback {n : ℕ} (ρ : ℝ × M → M) (A : NativeForm E M n)
    (p : M) (t : ℝ) : (TangentSpace IE p) [⋀^Fin n]→L[ℝ] ℝ :=
  (A (ρ (t,p))).compContinuousLinearMap (mfderiv IE IE (fun q : M => ρ (t,q)) p)

omit [IsManifold IE ∞ M] in
def nativeLie {n : ℕ} (ρ : ℝ × M → M) (A : NativeForm E M n) : NativeForm E M n :=
  fun p => deriv (show ℝ → AlternatingForm E n from nativePullback ρ A p) 0

omit [IsManifold IE ∞ M] in
def chartFlow (ρ : ℝ × M → M) (p : M) (z : ℝ × E) : E :=
  let c := chartAt E p
  c (ρ (z.1,c.symm z.2))

private theorem chartFlow_smoothAt {ρ : ℝ × M → M} (p : M) (t : ℝ) {x : E}
    (hx : x ∈ (chartAt E p).target)
    (hρ : ContMDiffAt IP IE 2 ρ (t,(chartAt E p).symm x))
    (hy : ρ (t,(chartAt E p).symm x) ∈ (chartAt E p).source) :
    ContDiffAt ℝ 2 (chartFlow ρ p) (t,x) := by
  let c := chartAt E p
  have hi : ContMDiffAt IE IE 2 c.symm x :=
    (contMDiffOn_chart_symm (I := IE) x hx).contMDiffAt (c.open_target.mem_nhds hx)
  have ho : ContMDiffAt IE IE 2 c (ρ (t,c.symm x)) :=
    (contMDiffOn_chart (I := IE) _ hy).contMDiffAt (c.open_source.mem_nhds hy)
  have h₁ : ContMDiffAt IEP IR 2 (fun z : ℝ × E => z.1) (t,x) :=
    contDiff_fst.contDiffAt.contMDiffAt
  have h₂ : ContMDiffAt IEP IE 2 (fun z : ℝ × E => z.2) (t,x) :=
    contDiff_snd.contDiffAt.contMDiffAt
  have hci : ContMDiffAt IEP IP 2 (fun z : ℝ × E => (z.1,c.symm z.2)) (t,x) :=
    h₁.prodMk (hi.comp (t,x) h₂)
  exact (ho.comp (t,x) (hρ.comp (t,x) hci)).contDiffAt

omit [NormedSpace ℝ E] [IsManifold IE ∞ M] in
private theorem chartFlow_zero_germ {ρ : ℝ × M → M} (p : M)
    (h0 : ∀ᶠ q in 𝓝 p, ρ (0,q) = q) :
    (fun x : E => chartFlow ρ p (0,x)) =ᶠ[𝓝 (chartAt E p p)] id := by
  let c := chartAt E p
  have hp := mem_chart_source E p
  have hx := c.map_source hp
  have hc : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    have h := (c.continuousAt_symm hx).tendsto
    rwa [c.left_inv hp] at h
  filter_upwards [hc.eventually h0,c.open_target.mem_nhds hx] with x h₁ h₂
  change c (ρ (0,c.symm x)) = x
  rw [h₁,c.right_inv h₂]

private theorem chartFlow_time_germ {ρ : ℝ × M → M} (p : M) {S : Set (ℝ × M)}
    (hS : IsOpen S) (hp : (0,p) ∈ S)
    (hρ : ContMDiffOn IP IE 2 ρ S) (h0 : ∀ᶠ q in 𝓝 p, ρ (0,q) = q) :
    initialVelocity (chartFlow ρ p) =ᶠ[𝓝 (chartAt E p p)] chartField (nativeInitialVelocity ρ) p := by
  let c := chartAt E p
  have hcp := mem_chart_source E p
  have htp := c.map_source hcp
  have hEq : c.symm (c p) = p := c.left_inv hcp
  have hct : Tendsto (fun x : E => ((0:ℝ),c.symm x)) (𝓝 (c p)) (𝓝 ((0:ℝ),p)) := by
    have h := (continuousAt_const (y := (0:ℝ))).prodMk (c.continuousAt_symm htp)
    simpa only [hEq] using h.tendsto
  have hc : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    have h := (c.continuousAt_symm htp).tendsto
    rwa [hEq] at h
  filter_upwards [hct.eventually (hS.mem_nhds hp), hc.eventually h0,
    c.open_target.mem_nhds htp] with x hxS h₀ hxt
  let q := c.symm x
  have hq := c.map_target hxt
  have hr : ContMDiffAt IP IE 2 ρ (0,q) := (hρ _ hxS).contMDiffAt (hS.mem_nhds hxS)
  have hR : ρ (0,q) ∈ c.source := by rw [h₀]; exact hq
  have hcf := chartFlow_smoothAt p 0 hxt hr hR
  have hv : HasDerivAt (fun t => chartFlow ρ p (t,x)) (initialVelocity (chartFlow ρ p) x) 0 :=
    hasDerivAt_timePoint (hcf.differentiableAt (by decide))
  have hi : ContMDiffAt IR IP 2 (fun t : ℝ => (t,q)) 0 := contMDiffAt_id.prodMk contMDiffAt_const
  have hm := hr.comp 0 hi
  have hm' : MDifferentiableAt IR IE (fun t : ℝ => ρ (t,q)) 0 :=
    hm.mdifferentiableAt (by decide)
  have hchart := (mdifferentiable_chart (I := IE) p).mdifferentiableAt hR
  have hd := mfderiv_comp 0 hchart hm'
  rw [mfderiv_eq_fderiv] at hd
  have hh := congrArg (fun L : ℝ →L[ℝ] E => L 1) hd
  change deriv (fun t => chartFlow ρ p (t,x)) 0 =
    (mfderiv IE IE c (ρ (0,q))) (nativeInitialVelocity ρ q) at hh
  rw [h₀] at hh
  exact hv.deriv.symm.trans hh

private theorem pullback_chart_same_germ {n : ℕ} {ρ : ℝ × M → M}
    (A : NativeForm E M n) (p : M) {S : Set (ℝ × M)}
    (hS : IsOpen S) (hp : (0,p) ∈ S) (hρ : ContMDiffOn IP IE 2 ρ S) (h0 : ρ (0,p) = p) :
    (show ℝ → AlternatingForm E n from nativePullback ρ A p) =ᶠ[𝓝 (0:ℝ)]
      pullbackFamily (chartFlow ρ p) (chartForm A p) (chartAt E p p) := by
  let c := chartAt E p
  let x := c p
  have hpc := mem_chart_source E p
  have hxc := c.map_source hpc
  have hx := c.left_inv hpc
  have hi (t : ℝ) : ContMDiffAt IR IP 2 (fun t : ℝ => (t,p)) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have h0ρ : ContMDiffAt IP IE 2 ρ (0,p) := (hρ _ hp).contMDiffAt (hS.mem_nhds hp)
  have hcρ : ContinuousAt (fun t : ℝ => ρ (t,p)) 0 := (h0ρ.comp 0 (hi 0)).continuousAt
  have hq₀ : ρ (0,p) ∈ c.source := h0.symm ▸ hpc
  filter_upwards [(hi 0).continuousAt.tendsto.eventually (hS.mem_nhds hp),
    hcρ.tendsto.eventually (c.open_source.mem_nhds hq₀)] with t htS htc
  let q := ρ (t,p)
  let P := fun r : M => ρ (t,r)
  let D : E →L[ℝ] E := mfderiv IE IE P p
  let V : E →L[ℝ] E := mfderiv IE IE c q
  let W : E →L[ℝ] E := mfderiv IE IE c.symm (c q)
  let U : E →L[ℝ] E := mfderiv IE IE c.symm x
  have htρ := (hρ _ htS).contMDiffAt (hS.mem_nhds htS)
  have hiP : ContMDiffAt IE IP 2 (fun r : M => (t,r)) p :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hP : MDifferentiableAt IE IE P p := (htρ.comp p hiP).mdifferentiableAt (by decide)
  have hcInv := (mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm hxc
  have hcD := (mdifferentiable_chart (I := IE) p).mdifferentiableAt htc
  have hP' : MDifferentiableAt IE IE P (c.symm x) := hx.symm ▸ hP
  have hchain : spatialDerivative (chartFlow ρ p) t x = V.comp (D.comp U) := by
    have h₁ := mfderiv_comp x hP' hcInv
    have h₂ := mfderiv_comp x (show MDifferentiableAt IE IE c (P (c.symm x)) by rw [hx]; exact hcD)
      (hP'.comp x hcInv)
    rw [h₁,mfderiv_eq_fderiv] at h₂
    change fderiv ℝ (fun y => c (P (c.symm y))) x =
      (mfderiv IE IE c (P (c.symm x)) : E →L[ℝ] E).comp ((mfderiv IE IE P (c.symm x)).comp U) at h₂
    rw [hx] at h₂
    exact h₂
  have hU : U = .id ℝ E := by
    let e := extChartAt IE p
    have hf : (⇑e : M → E) = c := rfl
    have hs : (⇑e.symm : E → M) = c.symm := by rw [extChartAt_coe_symm]; rfl
    have hr : range IE = (univ : Set E) := by simp
    have h := mfderivWithin_range_extChartAt_symm (I := IE) (x := p)
    change (mfderivWithin IE IE e.symm (range IE) (e p) : E →L[ℝ] E) = .id ℝ E at h
    rwa [hr,mfderivWithin_univ,hf,hs] at h
  have he : c.symm (c q) = q := c.left_inv htc
  have hW : W.comp V = .id ℝ E := (mdifferentiable_chart (I := IE) p).symm_comp_deriv htc
  have hfl : chartFlow ρ p (t,x) = c q := by change c (ρ (t,c.symm x)) = c q; rw [hx]
  unfold nativePullback pullbackFamily
  rw [hfl,hchain,hU,ContinuousLinearMap.comp_id]
  change (A q).compContinuousLinearMap D =
    ((show AlternatingForm E n from A (c.symm (c q))).compContinuousLinearMap W).compContinuousLinearMap
      (V.comp D)
  rw [he]
  ext v
  change A q (fun i => D (v i)) = A q (fun i => W (V (D (v i))))
  congr 1
  funext i
  exact (congrArg (fun L : E →L[ℝ] E => L (D (v i))) hW).symm

/-- Original arbitrary-form commutator at any point. The smooth family
is needed only as an actual germ at time zero, not as a globally complete flow.
The native vector field generated by its initial velocity is exactly the one
in the manifold bracket. -/
theorem original_lie_insert_commutator {n : ℕ} {ρ : ℝ × M → M}
    (A : NativeForm E M (n+1)) (Y : (p : M) → TangentSpace IE p) (p : M)
    (hY : ContMDiff IE (IE).tangent 1 (fun q => (⟨q,Y q⟩ : TangentBundle IE M)))
    (hA : DifferentiableAt ℝ (chartForm A p) (chartAt E p p))
    {S : Set (ℝ × M)} (hS : IsOpen S) (hp : (0,p) ∈ S)
    (hρ : ContMDiffOn IP IE 2 ρ S) (h0 : ∀ᶠ q in 𝓝 p, ρ (0,q) = q) :
    nativeLie ρ (nativeInsert Y A) p - nativeInsert Y (nativeLie ρ A) p =
      nativeInsert (VectorField.mlieBracket IE (nativeInitialVelocity ρ) Y) A p := by
  let c := chartAt E p
  let x := c p
  have hpc := mem_chart_source E p
  have hxc := c.map_source hpc
  have hx : c.symm x = p := c.left_inv hpc
  have hp0 : ρ (0,p) = p := Filter.EventuallyEq.eq_of_nhds h0
  have hρp : ContMDiffAt IP IE 2 ρ (0,p) := (hρ _ hp).contMDiffAt (hS.mem_nhds hp)
  have hρc : ContDiffAt ℝ 2 (chartFlow ρ p) (0,x) := by
    apply chartFlow_smoothAt p 0 hxc
    · rwa [hx]
    · rwa [hx,hp0]
  have h0c := chartFlow_zero_germ (E := E) (ρ := ρ) p h0
  have hcf : ContinuousAt (fun t : ℝ => chartFlow ρ p (t,x)) 0 :=
    (hasDerivAt_timePoint (hρc.differentiableAt (by decide))).continuousAt
  have hcf0 : chartFlow ρ p (0,x) = x := h0c.eq_of_nhds
  have htgt : x ∈ c.target := hxc
  have hgerm : pullbackFamily (chartFlow ρ p) (chartForm (nativeInsert Y A) p) x =ᶠ[𝓝 (0:ℝ)]
      pullbackFamily (chartFlow ρ p) (insertField (chartField Y p) (chartForm A p)) x := by
    have hh : ∀ᶠ t : ℝ in 𝓝 0, chartFlow ρ p (t,x) ∈ c.target :=
      hcf.tendsto.eventually (c.open_target.mem_nhds (hcf0.symm ▸ htgt))
    filter_upwards [hh] with t ht
    unfold pullbackFamily
    rw [chartForm_nativeInsert Y A p ht]
  have hLA : nativeLie ρ A p = actualLie (chartFlow ρ p) (chartForm A p) x :=
    (pullback_chart_same_germ A p hS hp hρ hp0).deriv_eq
  have hLI : nativeLie ρ (nativeInsert Y A) p =
      actualLie (chartFlow ρ p) (insertField (chartField Y p) (chartForm A p)) x :=
    ((pullback_chart_same_germ (nativeInsert Y A) p hS hp hρ hp0).trans hgerm).deriv_eq
  have hB := native_bracket_chart_center (nativeInitialVelocity ρ) Y p
  have hBg : VectorField.lieBracket ℝ (initialVelocity (chartFlow ρ p)) (chartField Y p) x =
      VectorField.lieBracket ℝ (chartField (nativeInitialVelocity ρ) p) (chartField Y p) x :=
    Filter.EventuallyEq.lieBracket_vectorField_eq (𝕜 := ℝ) (chartFlow_time_germ p hS hp hρ h0)
      (Filter.EventuallyEq.rfl : chartField Y p =ᶠ[𝓝 x] chartField Y p)
  have hh := actual_lie_insert_commutator hρc h0c hA (chartField_differentiable Y hY p)
  rw [chartField_atCenter Y p, chartForm_atCenter A p, hBg, ← hB] at hh
  change (show AlternatingForm E n from nativeLie ρ (nativeInsert Y A) p) -
    (show AlternatingForm E (n+1) from nativeLie ρ A p).curryLeft (Y p) =
    (show AlternatingForm E (n+1) from A p).curryLeft
      (VectorField.mlieBracket IE (nativeInitialVelocity ρ) Y p)
  rw [hLI,hLA]
  exact hh

#print axioms pullback_chart_same_germ
#print axioms original_lie_insert_commutator

end CannasHarness.Ch18ActualLieInsertion
