import CannasHarness.Chapter06RelativePoincareComplete
import CannasHarness.CodexAIGCCohomology
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06DeRhamPullback
open Ch06LocalFormTransport Ch06NativeCartan Ch06NativeHomotopyCharts
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
variable {k : ℕ}

def pullbackLinear (f : M → N) : Form F N k →ₗ[ℝ] Form E M k where
  toFun A := Form.pullback (E := E) (F := F) f A
  map_add' A B := by funext p; ext vs; rfl
  map_smul' r A := by funext p; ext vs; rfl

/-- Actual pullback is locally C∞ on a manifold source as well as target. -/
theorem pullback_smoothOn (f : M → N) {V : Set M} {U : Set N}
    (hV : IsOpen V) (hU : IsOpen U) (hf : ContMDiffOn IE IF ∞ f V)
    (hImage : MapsTo f V U) (A : Form F N k) (hA : Form.IsSmoothOn A U) :
    Form.IsSmoothOn (Form.pullback (E := E) (F := F) f A) V := by
  intro p
  let c := chartAt E p
  let P := c.target ∩ c.symm ⁻¹' V
  have hP : IsOpen P := c.isOpen_inter_preimage_symm hV
  let g : E → N := f ∘ c.symm
  have hg : ContMDiffOn IE IF ∞ g P :=
    hf.comp ((show ContMDiffOn IE IE ∞ c.symm c.target from contMDiffOn_chart_symm).mono
      (show P⊆c.target from inter_subset_left)) (fun _ h => h.2)
  have hi : MapsTo g P U := fun _ h => hImage h.2
  have hG := model_pullback_smoothOn g hP hg A hU hA hi
  apply hG.congr
  intro y hy
  have hc : MDifferentiableAt IE IE c.symm y :=
    (mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm hy.1
  have hfAt := (hf _ hy.2).contMDiffAt (hV.mem_nhds hy.2)
  have hd := mfderiv_comp y (hfAt.mdifferentiableAt (by simp)) hc
  apply ContinuousAlternatingMap.ext
  intro vs
  change A (f (c.symm y))
      (fun i => (show E →L[ℝ] F from mfderiv IE IF f (c.symm y))
        ((show E →L[ℝ] E from mfderiv IE IE c.symm y) (vs i)))=
    A (g y) (fun i => (show E →L[ℝ] F from mfderiv IE IF g y) (vs i))
  exact congrArg (A (g y))
    (congrArg (fun L : E →L[ℝ] F => fun i => L (vs i)) hd).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem inChart_add (A B : Form E M k) (p : M) :
    (A+B).inChart p=A.inChart p+B.inChart p := by ext y vs; rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem inChart_smul (r : ℝ) (A : Form E M k) (p : M) :
    (r•A).inChart p=r•A.inChart p := by ext y vs; rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem smoothOn_zero (U : Set M) : Form.IsSmoothOn (0 : Form E M k) U := by
  intro p
  change ContDiffOn ℝ ∞ (fun _ : E => (0 : E [⋀^Fin k]→L[ℝ] ℝ))
    ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' U)
  exact contDiffOn_const

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem smoothOn_add (A B : Form E M k) {U : Set M}
    (hA : Form.IsSmoothOn A U) (hB : Form.IsSmoothOn B U) :
    Form.IsSmoothOn (A+B) U := by
  intro p
  rw [inChart_add]
  exact (hA p).add (hB p)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem smoothOn_smul (r : ℝ) (A : Form E M k) {U : Set M}
    (hA : Form.IsSmoothOn A U) : Form.IsSmoothOn (r•A) U := by
  intro p
  rw [inChart_smul]
  exact (hA p).const_smul r

omit [FiniteDimensional ℝ E] in
theorem exterior_zero (p : M) : Form.exteriorDerivative (0 : Form E M k) p=0 := by
  rw [exterior_at_base]
  change extDeriv (fun _ : E => (0 : E [⋀^Fin k]→L[ℝ] ℝ)) (chartAt E p p)=0
  rw [extDeriv,fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)

omit [FiniteDimensional ℝ E] in
theorem exterior_smul (r : ℝ) (A : Form E M k) (p : M) :
    Form.exteriorDerivative (r•A) p=r•Form.exteriorDerivative A p := by
  rw [exterior_at_base,inChart_smul,extDeriv_smul,exterior_at_base]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chart_differentiableAt (A : Form E M k) {U : Set M} (hU : IsOpen U)
    (hA : Form.IsSmoothOn A U) (p : M) (hp : p∈U) :
    DifferentiableAt ℝ (A.inChart p) (chartAt E p p) := by
  have hy := chartPatch_base (E := E) p hp
  exact ((hA p _ hy).contDiffAt ((chartPatch_open (E := E) p hU).mem_nhds hy)).differentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
theorem exterior_add (A B : Form E M k) {U : Set M} (hU : IsOpen U)
    (hA : Form.IsSmoothOn A U) (hB : Form.IsSmoothOn B U) (p : M) (hp : p∈U) :
    Form.exteriorDerivative (A+B) p=Form.exteriorDerivative A p+Form.exteriorDerivative B p := by
  rw [exterior_at_base,inChart_add,
    extDeriv_add (chart_differentiableAt A hU hA p hp) (chart_differentiableAt B hU hB p hp),
    exterior_at_base,exterior_at_base]

omit [FiniteDimensional ℝ E] in
/-- The span-based archived cocycles really are smooth closed forms:
finite linear combinations preserve BOTH analytic properties. -/
theorem cocycle_properties {U : Set M} (hU : IsOpen U) (A : Form E M k)
    (hA : A∈deRhamCocycles E M U k) :
    Form.IsSmoothOn A U ∧ ∀ p∈U, A.exteriorDerivative p=0 := by
  refine Submodule.span_induction (fun _ h => h) ?_ ?_ ?_ hA
  · exact ⟨smoothOn_zero U,fun p _ => exterior_zero p⟩
  · intro A B _ _ hA hB
    refine ⟨smoothOn_add A B hA.1 hB.1,?_⟩
    intro p hp
    rw [exterior_add A B hU hA.1 hB.1 p hp,hA.2 p hp,hB.2 p hp,zero_add]
  · intro r A _ hA
    refine ⟨smoothOn_smul r A hA.1,?_⟩
    intro p hp
    rw [exterior_smul,hA.2 p hp,smul_zero]

#print axioms pullback_smoothOn
#print axioms exterior_add
#print axioms cocycle_properties
end CannasHarness.Smooth.Ch06DeRhamPullback
