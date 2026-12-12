import CannasHarness.Chapter07TwoFormNondegenerateOpen
import CannasHarness.Chapter16BanyagaConvexPencil
import CannasHarness.CodexAIGCHamiltonian
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07NativePencilOpen
open Ch07TwoFormNondegenerateOpen Ch16BanyagaPencil

section Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem comp_pair (A : E [⋀^Fin 2]→L[ℝ]ℝ) (D : E→L[ℝ]E) (u v : E) :
    A.compContinuousLinearMap D ![u,v]=A ![D u,D v] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem radicalZero_comp_equiv (A : E [⋀^Fin 2]→L[ℝ]ℝ) (D : E≃L[ℝ]E) :
    radicalZero (A.compContinuousLinearMap D.toContinuousLinearMap) ↔ radicalZero A := by
  constructor
  · intro h u hu
    have hz : D.symm u=0 := h (D.symm u) (fun v=>by
      rw [comp_pair]
      change A ![D (D.symm u),D v]=0
      rw [D.apply_symm_apply]
      exact hu (D v))
    have he := congrArg D hz
    simpa only [D.apply_symm_apply,map_zero] using he
  · intro h u hu
    apply D.injective
    have hz : D u=0 := h (D u) (fun v=>by
      have hv := hu (D.symm v)
      rw [comp_pair] at hv
      change A ![D u,D (D.symm v)]=0 at hv
      rw [D.apply_symm_apply] at hv
      exact hv)
    simpa only [map_zero] using hz
end Linear

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Literal full ambient radical condition at an actual point. -/
def pointNondegenerate (w : Form E M 2) (p : M) : Prop :=
  radicalZero (show E [⋀^Fin 2]→L[ℝ]ℝ from w p)

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
theorem pointNondegenerate_iff (w : Form E M 2) (p : M) :
    pointNondegenerate w p ↔
      ∀ u : TangentSpace IE p,(∀ v : TangentSpace IE p,Form.eval₂ w p u v=0) → u=0 := Iff.rfl

omit [FiniteDimensional ℝ E] in
theorem chart_pointNondegenerate_iff (w : Form E M 2) (p : M) (y : E)
    (hy : y∈(chartAt E p).target) :
    radicalZero (w.inChart p y) ↔ pointNondegenerate w ((chartAt E p).symm y) := by
  let D : E≃L[ℝ]E := (mdifferentiable_chart (I := IE) p).symm.mfderiv hy
  change radicalZero ((show E [⋀^Fin 2]→L[ℝ]ℝ from w ((chartAt E p).symm y)).compContinuousLinearMap
     (show E→L[ℝ]E from mfderiv IE IE (chartAt E p).symm y)) ↔ _
  exact radicalZero_comp_equiv _ D

/-- Actual open native locus of all nondegenerate affine-pencil
fibres in REAL time times original M. Nondegeneracy is not assumed
for the path, only for the original reference symplectic form. -/
theorem pencil_locus_open (w₀ w₁ : SymplecticForm E M) :
    IsOpen {z : ℝ×M | pointNondegenerate (pencil w₀ w₁ z.1) z.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨t,x⟩ hz
  let c := chartAt E x
  let y := c x
  have hx : x∈c.source := mem_chart_source E x
  have hy : y∈c.target := c.map_source hx
  let C := contractionEquiv w₀ x
  letI : FiniteDimensional ℝ (E [⋀^Fin 1]→L[ℝ]ℝ) :=
    FiniteDimensional.of_injective C.symm.toLinearMap C.symm.injective
  let e : E≃L[ℝ](E [⋀^Fin 1]→L[ℝ]ℝ) := C.toContinuousLinearEquiv
  let A : ℝ×E→E [⋀^Fin 2]→L[ℝ]ℝ := fun z=>(pencil w₀ w₁ z.1).inChart x z.2
  have hA : ContDiffAt ℝ ∞ A (t,y) :=
    (pencil_joint_smooth w₀ w₁ univ x).contDiffAt
      ((isOpen_univ.prod c.open_target).mem_nhds ⟨mem_univ t,hy⟩)
  have hJ : ContinuousAt (fun z : ℝ×M=>(z.1,c z.2)) (t,x) :=
    continuous_fst.continuousAt.prodMk
      ((c.continuousAt hx).comp continuous_snd.continuousAt)
  have hCoeff : ContinuousAt (fun z : ℝ×M=>(pencil w₀ w₁ z.1).inChart x (c z.2)) (t,x) :=
    ContinuousAt.comp (f := fun z : ℝ×M=>(z.1,c z.2)) (g := A) hA.continuousAt hJ
  have hbase : radicalZero ((pencil w₀ w₁ t).inChart x y) := by
    apply (chart_pointNondegenerate_iff (pencil w₀ w₁ t) x y hy).mpr
    change pointNondegenerate (pencil w₀ w₁ t) (c.symm y)
    rw [show c.symm y=x from c.left_inv hx]
    exact hz
  have hNear : ∀ᶠ z : ℝ×M in 𝓝 (t,x),
      radicalZero ((pencil w₀ w₁ z.1).inChart x (c z.2)) :=
    hCoeff ((radicalZero_isOpen e).mem_nhds hbase)
  have hChart : ∀ᶠ z : ℝ×M in 𝓝 (t,x),z.2∈c.source :=
    continuous_snd.continuousAt (c.open_source.mem_nhds hx)
  filter_upwards [hNear,hChart] with z hrad hsrc
  have h := (chart_pointNondegenerate_iff (pencil w₀ w₁ z.1) x (c z.2) (c.map_source hsrc)).mp hrad
  change pointNondegenerate (pencil w₀ w₁ z.1) (c.symm (c z.2)) at h
  rw [c.left_inv hsrc] at h
  exact h

/-- The whole closed-time pencil nondegeneracy locus is OPEN in M,
by actual compact-time tube lemma, not an infinite intersection claim. -/
theorem uniform_pencil_locus_open (w₀ w₁ : SymplecticForm E M) :
    IsOpen {p : M | ∀ t∈timeInterval,pointNondegenerate (pencil w₀ w₁ t) p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hprod : timeInterval×ˢ({p} : Set M)⊆
      {z : ℝ×M | pointNondegenerate (pencil w₀ w₁ z.1) z.2} := by
    rintro ⟨t,q⟩ ⟨ht,hq⟩
    have hqp : q=p := mem_singleton_iff.mp hq
    subst q
    exact hp t ht
  obtain ⟨A,B,_,hB,hIA,hpB,hAB⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (pencil_locus_open w₀ w₁) hprod
  apply Filter.mem_of_superset (hB.mem_nhds (hpB (mem_singleton p)))
  intro q hq t ht
  exact hAB (show (t,q)∈A×ˢB from ⟨hIA ht,hq⟩)

#print axioms radicalZero_comp_equiv
#print axioms pointNondegenerate_iff
#print axioms chart_pointNondegenerate_iff
#print axioms pencil_locus_open
#print axioms uniform_pencil_locus_open
end CannasHarness.Smooth.Ch07NativePencilOpen
