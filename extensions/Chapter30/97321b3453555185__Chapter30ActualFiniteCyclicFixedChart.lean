import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Connected.Clopen

/-! Finite cyclic identity-jet rigidity using the actual finite
average of native chart coordinates. No compact-group linearization,
Haar averaging or fixed-locus geometry is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30FiniteCyclicNull

def actualNativeFixedPoints {M : Type*} (σ : M → M) : Set M := {p | σ p=p}

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

/-- The actual self-map expressed in the original chart centered
at the fixed point. -/
def actualCyclicChartMap (σ : M → M) (p : M) : E → E :=
  extChartAt IE p ∘ σ ∘ (extChartAt IE p).symm

def actualCyclicChartDomain (σ : M → M) (p : M) : Set E :=
  let φ := extChartAt IE p
  φ.target ∩ φ.symm ⁻¹' (σ ⁻¹' φ.source)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_finite_cyclic_chart_window
    (σ : M → M) (hσ : ContMDiff IE IE ∞ σ) (p : M) (hp : σ p=p) :
    IsOpen (actualCyclicChartDomain (E:=E) σ p) ∧
      extChartAt IE p p∈actualCyclicChartDomain (E:=E) σ p ∧
      ContDiffOn ℝ ∞ (actualCyclicChartMap (E:=E) σ p) (actualCyclicChartDomain (E:=E) σ p) := by
  let φ := extChartAt IE p
  let V := actualCyclicChartDomain (E:=E) σ p
  have hV : IsOpen V := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) ((isOpen_extChartAt_source p).preimage hσ.continuous)
  have h0 : φ.symm (φ p)=p := φ.left_inv (mem_extChartAt_source p)
  have hVm : φ p∈V := by
    refine ⟨mem_extChartAt_target p,?_⟩
    change σ (φ.symm (φ p))∈φ.source
    rw [h0,hp]
    exact mem_extChartAt_source p
  have hC : ContMDiffOn IE IE ∞ φ φ.source := by
    change ContMDiffOn IE IE ∞ (extChartAt IE p) (extChartAt IE p).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt (I:=IE) (x:=p)
  have hS : ContMDiffOn IE IE ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm p
  have hB : ContMDiffOn IE IE ∞ (σ ∘ φ.symm) V :=
    hσ.comp_contMDiffOn (hS.mono inter_subset_left)
  refine ⟨hV,hVm,?_⟩
  exact (hC.comp hB (fun _ hy => hy.2)).contDiffOn

theorem actual_finite_cyclic_chart_center_fderiv
    (σ : M → M) (hσ : ContMDiff IE IE ∞ σ) (p : M) (hp : σ p=p) :
    fderiv ℝ (actualCyclicChartMap σ p) (extChartAt IE p p) =
      (mfderiv IE IE σ p : E →L[ℝ] E) := by
  let φ := extChartAt IE p
  let u := φ p
  let L : E→L[ℝ]E := mfderiv IE IE σ p
  have h0 : φ.symm u=p := φ.left_inv (mem_extChartAt_source p)
  have hσp : σ (φ.symm u)=p := by rw [h0,hp]
  have hC : ContMDiffAt IE IE ∞ φ p := contMDiffAt_extChartAt (I:=IE) (x:=p)
  have hA : HasMFDerivAt IE IE φ p (ContinuousLinearMap.id ℝ E) :=
    (mfderiv_extChartAt_self (I:=IE) (x:=p)) ▸ (hC.mdifferentiableAt (by simp)).hasMFDerivAt
  have hS : HasMFDerivAt IE IE φ.symm u (ContinuousLinearMap.id ℝ E) := by
    have hT : ContMDiffOn IE IE ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm p
    have hu : u∈φ.target := mem_extChartAt_target p
    have hd := ((hT u hu).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hu)).mdifferentiableAt (by simp)
    have hJ := mfderivWithin_range_extChartAt_symm (I:=IE) (x:=p)
    change (mfderivWithin IE IE φ.symm (range IE) u : E →L[ℝ]E)=ContinuousLinearMap.id ℝ E at hJ
    rw [ModelWithCorners.range_eq_univ IE,mfderivWithin_univ] at hJ
    exact hJ ▸ hd.hasMFDerivAt
  have hD : HasMFDerivAt IE IE σ (φ.symm u) L := by
    rw [h0]
    exact (hσ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hA' : HasMFDerivAt IE IE φ (σ (φ.symm u)) (ContinuousLinearMap.id ℝ E) := by
    rwa [hσp]
  have h := (hA'.comp u (hD.comp u hS)).hasFDerivAt
  have h' : HasFDerivAt (actualCyclicChartMap σ p)
      ((ContinuousLinearMap.id ℝ E).comp (L.comp (ContinuousLinearMap.id ℝ E))) u := h
  rw [ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp] at h'
  exact h'.fderiv

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem iterate_native_identity_jet
    (σ : M → M) (hσ : ContMDiff IE IE ∞ σ) (p : M) (hp : σ p=p)
    (hD : (mfderiv IE IE σ p : E →L[ℝ] E)=ContinuousLinearMap.id ℝ E) :
    ∀ j : ℕ, HasMFDerivAt IE IE (σ^[j]) p (ContinuousLinearMap.id ℝ E) := by
  have hDσ : HasMFDerivAt IE IE σ p (ContinuousLinearMap.id ℝ E) :=
    hD ▸ (hσ.mdifferentiableAt (by simp)).hasMFDerivAt
  intro j
  induction j with
  | zero =>
    change HasMFDerivAt IE IE id p _
    exact hasMFDerivAt_id (I:=IE) p
  | succ n ih =>
    have hσ' : HasMFDerivAt IE IE σ ((σ^[n]) p) (ContinuousLinearMap.id ℝ E) := by
      rwa [Function.iterate_fixed hp n]
    have he : σ^[n.succ]=σ ∘ σ^[n] := Function.iterate_succ' σ n
    rw [he]
    have h : HasMFDerivAt IE IE (σ ∘ σ^[n]) p
        ((ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.id ℝ E)) := hσ'.comp p ih
    rwa [ContinuousLinearMap.id_comp] at h

variable [FiniteDimensional ℝ E]

/-- The zero-displacement-derivative case is not treated as a
submersion. Instead, the literal cyclic average gives an injective
chart germ which is invariant under the actual cyclic generator. -/
theorem actual_identity_jet_finite_iterate_fixes_neighborhood
    (σ : M → M) (hσ : ContMDiff IE IE ∞ σ) (n : ℕ) (hn : 0<n) (hper : σ^[n]=id)
    (p : M) (hp : σ p=p)
    (hD : (mfderiv IE IE σ p : E →L[ℝ] E)=ContinuousLinearMap.id ℝ E) :
    p∈interior (actualNativeFixedPoints σ) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let φ := extChartAt IE p
  let u := φ p
  let g (j : ℕ) : E → E := actualCyclicChartMap (σ^[j]) p
  let avg : E → E := fun y => (n:ℝ)⁻¹ • ∑ j ∈ Finset.range n, g j y
  have hg (j : ℕ) : ContDiffAt ℝ ∞ (g j) u := by
    obtain ⟨hV,hu,hOn⟩ :=
      actual_finite_cyclic_chart_window (σ^[j]) (hσ.iterate j) p (Function.iterate_fixed hp j)
    exact hOn.contDiffAt (hV.mem_nhds hu)
  have hd (j : ℕ) : HasFDerivAt (g j) (ContinuousLinearMap.id ℝ E) u := by
    have hj := actual_finite_cyclic_chart_center_fderiv (σ^[j]) (hσ.iterate j) p (Function.iterate_fixed hp j)
    rw [(iterate_native_identity_jet σ hσ p hp hD j).mfderiv] at hj
    exact hj ▸ ((hg j).differentiableAt (by simp)).hasFDerivAt
  have hc : ContDiffAt ℝ ∞ avg u :=
    (ContDiffAt.sum (s:=Finset.range n) (fun j _ => hg j)).const_smul _
  have hn0 : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hL : (n:ℝ)⁻¹ • (∑ _j ∈ Finset.range n, ContinuousLinearMap.id ℝ E)=
      ContinuousLinearMap.id ℝ E := by
    rw [Finset.sum_const,Finset.card_range,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      inv_mul_cancel₀ hn0,one_smul]
  have hA := (HasFDerivAt.fun_sum (u:=Finset.range n) (fun j _ => hd j)).const_smul (n:ℝ)⁻¹
  have hA' : HasFDerivAt avg (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap u := by
    change HasFDerivAt avg (ContinuousLinearMap.id ℝ E) u
    rwa [hL] at hA
  let e := hc.toOpenPartialHomeomorph avg hA' (by simp)
  have he : u∈e.source := hc.mem_toOpenPartialHomeomorph_source hA' (by simp)
  let V := φ.source ∩ φ ⁻¹' e.source
  have hVo : IsOpen V := isOpen_extChartAt_preimage' p e.open_source
  have hpV : p∈V := ⟨mem_extChartAt_source p,he⟩
  let b : M → E := fun q => (n:ℝ)⁻¹ • ∑ j ∈ Finset.range n, φ ((σ^[j]) q)
  have hB (q : M) (hq : q∈φ.source) : avg (φ q)=b q := by
    change (n:ℝ)⁻¹ • (∑ j ∈ Finset.range n, φ ((σ^[j]) (φ.symm (φ q)))) =
      (n:ℝ)⁻¹ • (∑ j ∈ Finset.range n, φ ((σ^[j]) q))
    rw [φ.left_inv hq]
  have hIn : Set.InjOn b V := by
    intro y hy z hz h
    apply φ.injOn hy.1 hz.1
    apply e.injOn hy.2 hz.2
    change avg (φ y)=avg (φ z)
    rw [hB y hy.1,hB z hz.1]
    exact h
  have hinv (q : M) : b (σ q)=b q := by
    let k (j : ℕ) := φ ((σ^[j]) q)
    have hk : k n=k 0 := by simp only [k,hper,Function.iterate_zero,id_eq]
    have hSum : (∑j ∈ Finset.range n,k (j+1)) = ∑j ∈ Finset.range n,k j := by
      apply add_right_cancel (b:=k 0)
      rw [←Finset.sum_range_succ' k n,Finset.sum_range_succ k n,hk]
    change (n:ℝ)⁻¹ • (∑j ∈ Finset.range n,φ ((σ^[j]) (σ q)))=
      (n:ℝ)⁻¹ • (∑j ∈ Finset.range n,φ ((σ^[j]) q))
    simp_rw [←Function.iterate_succ_apply]
    exact congrArg (fun x : E => (n:ℝ)⁻¹ • x) hSum
  rw [mem_interior_iff_mem_nhds]
  have hW : IsOpen (V ∩ σ ⁻¹' V) := hVo.inter (hVo.preimage hσ.continuous)
  refine Filter.mem_of_superset (hW.mem_nhds ⟨hpV,?_⟩) ?_
  · change σ p∈V
    rwa [hp]
  · intro q hq
    exact hIn hq.2 hq.1 (hinv q)

variable [T2Space M]

/-- No assumed analyticity: the identity first jet arising on the
interior of the fixed set persists to its closure and the finite
cyclic chart forces that closure to be the same interior. -/
theorem actual_finite_cyclic_fixed_interior_closed
    (σ : M → M) (hσ : ContMDiff IE IE ∞ σ) (n : ℕ) (hn : 0<n) (hper : σ^[n]=id) :
    IsClosed (interior (actualNativeFixedPoints σ)) := by
  let S := interior (actualNativeFixedPoints σ)
  have hsfx : IsClosed (actualNativeFixedPoints σ) := isClosed_eq hσ.continuous continuous_id
  apply isClosed_of_closure_subset
  intro p hpS
  have hp : σ p=p := closure_minimal interior_subset hsfx hpS
  let φ := extChartAt IE p
  let V := actualCyclicChartDomain (E:=E) σ p
  let W := φ.source ∩ φ ⁻¹' V
  let g := actualCyclicChartMap (E:=E) σ p
  obtain ⟨hV,hu,hg⟩ := actual_finite_cyclic_chart_window σ hσ p hp
  have hpW : p∈W := ⟨mem_extChartAt_source p,hu⟩
  have hW : IsOpen W := isOpen_extChartAt_preimage' p hV
  let A (q : M) := fderiv ℝ g (φ q)
  have hA : ContinuousAt A p :=
    ((hg.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hu)).comp
      (continuousAt_extChartAt (I:=IE) p)
  have hcl : p∈closure (S ∩ W) := mem_closure_iff_frequently.mpr
    ((mem_closure_iff_frequently.mp hpS).and_eventually (hW.mem_nhds hpW))
  have hIm : A '' (S ∩ W) ⊆ {ContinuousLinearMap.id ℝ E} := by
    rintro _ ⟨q,⟨hq,hqW⟩,rfl⟩
    have hy : φ q∈φ.target := φ.map_source hqW.1
    have hq0 : φ.symm (φ q)=q := φ.left_inv hqW.1
    have hs : S∈𝓝 (φ.symm (φ q)) := by
      rw [hq0]
      exact isOpen_interior.mem_nhds hq
    have hpre : ∀ᶠ x in 𝓝 (φ q), φ.symm x∈S :=
      (continuousAt_extChartAt_symm'' (I:=IE) hy).preimage_mem_nhds hs
    have hgId : g=ᶠ[𝓝 (φ q)] (id : E→E) := by
      filter_upwards [hpre, (isOpen_extChartAt_target p).mem_nhds hy] with x hx hxT
      change φ (σ (φ.symm x))=x
      have hxF : φ.symm x∈actualNativeFixedPoints σ := interior_subset (show φ.symm x∈S from hx)
      rw [show σ (φ.symm x)=φ.symm x from hxF,φ.right_inv hxT]
    exact mem_singleton_iff.mpr
      (hgId.fderiv_eq.trans (hasFDerivAt_id (φ q)).fderiv)
  have hAp : A p=ContinuousLinearMap.id ℝ E := mem_singleton_iff.mp
    (closure_minimal hIm isClosed_singleton (mem_closure_image hA hcl))
  have hpDer := (actual_finite_cyclic_chart_center_fderiv σ hσ p hp).symm.trans hAp
  exact actual_identity_jet_finite_iterate_fixes_neighborhood σ hσ n hn hper p hp hpDer

variable [PreconnectedSpace M]

/-- A genuinely nonidentity finite-order transformation has no
identity first jet at ANY fixed point on the original connected
manifold. -/
theorem actual_nontrivial_finite_cyclic_fixed_chart_nonidentity_fderiv
    (σ : M → M) (hσ : ContMDiff IE IE ∞ σ) (n : ℕ) (hn : 0<n) (hper : σ^[n]=id)
    (hMove : ∃ q, σ q≠q) (p : M) (hp : σ p=p) :
    fderiv ℝ (actualCyclicChartMap σ p) (extChartAt IE p p)≠ContinuousLinearMap.id ℝ E := by
  intro h
  have hpD := (actual_finite_cyclic_chart_center_fderiv σ hσ p hp).symm.trans h
  have hpI := actual_identity_jet_finite_iterate_fixes_neighborhood σ hσ n hn hper p hp hpD
  have hi := isClopen_iff.mp ⟨actual_finite_cyclic_fixed_interior_closed σ hσ n hn hper,isOpen_interior⟩
  rcases hi with h0|hu
  · rw [h0] at hpI
    exact hpI
  · obtain ⟨q,hq⟩ := hMove
    have hqI : q∈interior (actualNativeFixedPoints σ) := by rw [hu]; exact mem_univ _
    exact hq (show q∈actualNativeFixedPoints σ from interior_subset hqI)

#print axioms actual_finite_cyclic_chart_window
#print axioms actual_finite_cyclic_chart_center_fderiv
#print axioms actual_identity_jet_finite_iterate_fixes_neighborhood
#print axioms actual_finite_cyclic_fixed_interior_closed
#print axioms actual_nontrivial_finite_cyclic_fixed_chart_nonidentity_fderiv
end CannasHarness.Smooth.Ch30FiniteCyclicNull
