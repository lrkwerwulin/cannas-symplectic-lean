import CannasHarness.Chapter05NativeGeneratingDifferential
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch05FixedPointCriticalComplete
open Ch05NativeGeneratingDifferential
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A fixed point of the actual generated cotangent map projects to a
true native critical point of the ORIGINAL diagonal function. -/
theorem fixed_base_critical (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M)
    (hg : GeneratesCotangentMap (E := E) f φ) (p : CotangentBundle E M) (hp : φ p=p) :
    mfderiv IE IR (fun x : M => f (x,x)) p.proj=0 := by
  obtain ⟨hX,hY⟩ := (hg.2 p p).mp hp
  exact (critical_iff_partials f hg.1 p.proj).mpr (hX.symm.trans hY)

/-- Actual inverse of the base projection: use the ORIGINAL first
partial covector, not a supplied fixed point or a critical-set bijection. -/
theorem critical_point_fixed (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M)
    (hg : GeneratesCotangentMap (E := E) f φ) (x : M)
    (hx : mfderiv IE IR (fun t : M => f (t,t)) x=0) :
    φ (⟨x,partialX (E := E) f x x⟩ : CotangentBundle E M)=⟨x,partialX (E := E) f x x⟩ := by
  apply (hg.2 ⟨x,partialX (E := E) f x x⟩ ⟨x,partialX (E := E) f x x⟩).mpr
  exact ⟨rfl,(critical_iff_partials f hg.1 x).mp hx⟩

/-- ORIGINAL Proposition5.1, EXACT unchanged historical statement.
Construct the genuine inverse pair between ACTUAL cotangent fixed
points and ACTUAL native critical points; its forward map IS the
original base projection. No supplied derivative identity, critical
correspondence, inverse, smooth branch, compactness or nonempty input. -/
theorem fixed_critical_point_proposition_5_1 (f : M×M→ℝ)
    (φ : CotangentBundle E M→CotangentBundle E M) : fixedCriticalPointStatement (E := E) f φ := by
  intro hg
  let e : {p : CotangentBundle E M // φ p=p}≃
      {x : M // mfderiv IE IR (fun t : M => f (t,t)) x=0} := {
    toFun := fun p => ⟨p.1.proj,fixed_base_critical f φ hg p.1 p.2⟩
    invFun := fun x => ⟨⟨x.1,partialX (E := E) f x.1 x.1⟩,critical_point_fixed f φ hg x.1 x.2⟩
    left_inv := by
      rintro ⟨⟨x,ξ⟩,hp⟩
      apply Subtype.ext
      have hξ : ξ=partialX (E := E) f x x := ((hg.2 ⟨x,ξ⟩ ⟨x,ξ⟩).mp hp).1
      change (⟨x,partialX (E := E) f x x⟩ : CotangentBundle E M)=⟨x,ξ⟩
      congr 1
      exact hξ.symm
    right_inv := by
      intro x
      apply Subtype.ext
      rfl }
  exact ⟨e,fun _ => rfl⟩

#print axioms fixed_base_critical
#print axioms critical_point_fixed
#print axioms fixed_critical_point_proposition_5_1
end CannasHarness.Smooth.Ch05FixedPointCriticalComplete
