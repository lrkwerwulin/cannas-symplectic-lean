import CannasHarness.Chapter28NativeSaturatedMomentComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualInvariantComparisonOrbitGerm
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeSaturatedMomentComparison

variable {E F M N V G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [Group G] [MulAction G M] [MulAction G N]

/-- Once the actual comparison source is invariant, local original
fiber transitivity follows from the target's literal single orbit.
No connectedness or orbit-fiber premise is requested on the
original source in this construction. -/
theorem exists_actualLocalMomentOrbitGerm_of_invariantComparison
    (μ : M→V) (ν : N→V) (Ω : Form E M 2) (Ψ : Form F N 2)
    (C : ActualOpenHamiltonianComparison (G:=G) μ ν Ω Ψ)
    (hInv : ∀ (a:G)(x:C.source),a•x.val∈C.source)
    (p : C.source) (q : V) (hp : μ p.val=q)
    (hT : ∀ y : N,ν y=q→∃ a : G,a•(C.chart p:N)=y) :
    Nonempty (ActualLocalMomentOrbitGerm (G:=G) μ ν Ω Ψ q) := by
  let y : N := (C.chart p).val
  refine ⟨⟨C,p,y,hp,(C.moment p).trans hp,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨a,rfl⟩
    exact hInv a p
  · rintro _ ⟨a,rfl⟩
    have h := C.equivariant a p.val p.property (hInv a p)
    change a•(C.chart p:N)∈C.target
    exact (congrArg (fun z : N↦z∈C.target) h).mp (C.chart ⟨a•p.val,hInv a p⟩).property
  · intro x hx hq
    let a : C.source := ⟨x,hx⟩
    have ha : ν (C.chart a:N)=q := (C.moment a).trans hq
    obtain ⟨g,hg⟩ := hT _ ha
    have hEq := C.equivariant g p.val p.property (hInv g p)
    have hY : C.chart ⟨g•p.val,hInv g p⟩=C.chart a := Subtype.ext (hEq.trans hg)
    exact ⟨g,congrArg Subtype.val (C.chart.injective hY)⟩
  · intro x _ hx
    exact hT x hx

end CannasHarness.Chapter28ActualInvariantComparisonOrbitGerm
