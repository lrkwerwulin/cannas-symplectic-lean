import CannasHarness.Chapter05FixedPointCriticalComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasGeneratingRaw
open CannasHarness.Smooth Ch05NativeGeneratingDifferential Ch05FixedPointCriticalComplete
section General
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance generatingProductCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance

theorem raw_literal (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M) :
    fixedCriticalPointStatement (E := E) f φ := fixed_critical_point_proposition_5_1 f φ

/-- No abstract correspondence or derivative identity occurs as an input. -/
theorem raw_expanded (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M)
    (hg : GeneratesCotangentMap (E := E) f φ) :
    ∃ e : {p : CotangentBundle E M // φ p=p}≃
      {x : M // mfderiv IE IR (fun t : M => f (t,t)) x=0},
      ∀ p,(e p).1=p.1.proj := fixed_critical_point_proposition_5_1 f φ hg

theorem raw_fixed_to_critical (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M)
    (hg : GeneratesCotangentMap (E := E) f φ) (p : CotangentBundle E M) (hp : φ p=p) :
    mfderiv IE IR (fun x : M => f (x,x)) p.proj=0 := fixed_base_critical f φ hg p hp

/-- The actual cotangent inverse uses the correct ORIGINAL signed
partial, with no supplied fixed-point or inverse-map witness. -/
theorem raw_critical_lift (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M)
    (hg : GeneratesCotangentMap (E := E) f φ) (x : M)
    (hx : mfderiv IE IR (fun t : M => f (t,t)) x=0) :
    φ (⟨x,partialX (E := E) f x x⟩ : CotangentBundle E M)=⟨x,partialX (E := E) f x x⟩ :=
  critical_point_fixed f φ hg x hx

theorem raw_critical_partials (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f) (x : M) :
    mfderiv IE IR (fun t : M => f (t,t)) x=0 ↔
      partialX (E := E) f x x= -partialY (E := E) f x x := critical_iff_partials f hf x

theorem raw_actual_diagonal_derivative (f : M×M→ℝ) (hf : ContMDiff 𝓘(ℝ,E×E) IR ∞ f) (x : M) :
    (show E→L[ℝ]ℝ from mfderiv IE IR (fun t : M => f (t,t)) x)=
      (show E→L[ℝ]ℝ from partialX (E := E) f x x)+(show E→L[ℝ]ℝ from partialY (E := E) f x x) :=
  diagonal_derivative f hf x

theorem raw_empty [IsEmpty M] (f : M×M→ℝ) (φ : CotangentBundle E M→CotangentBundle E M) :
    fixedCriticalPointStatement (E := E) f φ := fixed_critical_point_proposition_5_1 f φ
end General

theorem raw_zero_dimension {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin 0→ℝ) M]
    (f : M×M→ℝ) (φ : CotangentBundle (Fin 0→ℝ) M→CotangentBundle (Fin 0→ℝ) M) :
    fixedCriticalPointStatement (E := Fin 0→ℝ) f φ := fixed_critical_point_proposition_5_1 f φ

#print axioms raw_literal
#print axioms raw_expanded
#print axioms raw_fixed_to_critical
#print axioms raw_critical_lift
#print axioms raw_critical_partials
#print axioms raw_actual_diagonal_derivative
#print axioms raw_empty
#print axioms raw_zero_dimension
end CannasGeneratingRaw
