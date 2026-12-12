import CannasHarness.Chapter30ActualCechNativeRefinement
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawChoice
variable {E B I J K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [CompactSpace B]
  {U : I→Set B} {V : J→Set B}
theorem raw_actual_same_cocycle_primitive
    (hU : ∀ i,IsOpen (U i)) (cover : ∀ x,∃ i,x∈U i)
    {n : BookNativeCechRealTwo U} (a b : BookNativeCechDescent (E:=E) n) :
    ∃ θ : Form E B 1,θ.IsSmooth ∧
      ∀ x,b.curvature x-a.curvature x=Form.exteriorDerivative θ x := by
  obtain ⟨θ,hθ,he⟩ := book_native_cech_descent_exact_difference hU cover a b
  exact ⟨θ,hθ,fun x => congrFun he x⟩

theorem raw_actual_common_refinement_primitive
    {n : BookNativeCechRealTwo U} {m : BookNativeCechRealTwo V}
    (a : BookNativeCechDescent (E:=E) n) (b : BookNativeCechDescent (E:=E) m)
    (W : K→Set B) (hW : ∀ i,IsOpen (W i)) (cover : ∀ x,∃ i,x∈W i)
    (r : K→I) (s : K→J) (hr : ∀ i,W i⊆U (r i)) (hs : ∀ i,W i⊆V (s i))
    (q : K→K→B→ℝ)
    (hq : ∀ i j x,x∈W i → x∈W j → q i j =ᶠ[𝓝 x] fun _ => q i j x)
    (hδ : ∀ i j k x,x∈W i → x∈W j → x∈W k →
      m.coeff (s i) (s j) (s k) x =
      n.coeff (r i) (r j) (r k) x+q j k x-q i k x+q i j x) :
    ∃ θ : Form E B 1,θ.IsSmooth ∧
      ∀ x,b.curvature x-a.curvature x=Form.exteriorDerivative θ x := by
  obtain ⟨θ,hθ,he⟩ := book_native_cech_common_refinement_exact_difference
    a b W hW cover r s hr hs q hq (by
      intro i j k x hi hj hk
      rw [hδ i j k x hi hj hk,bookCechDeltaOne]
      abel)
  exact ⟨θ,hθ,fun x => congrFun he x⟩

omit [FiniteDimensional ℝ E] [T2Space B] [CompactSpace B] in
theorem raw_actual_sum_curvature
    (hU : ∀ i,IsOpen (U i)) {n m : BookNativeCechRealTwo U}
    (a : BookNativeCechDescent (E:=E) n) (b : BookNativeCechDescent (E:=E) m) :
    ∃ c : BookNativeCechDescent (E:=E) (n.add m),
      c.curvature=a.curvature+b.curvature ∧ c.curvature.IsClosed :=
  ⟨a.add hU b,rfl,(a.add hU b).curvatureClosed⟩
#print axioms raw_actual_same_cocycle_primitive
#print axioms raw_actual_common_refinement_primitive
#print axioms raw_actual_sum_curvature
end CannasHarness.Smooth.Ch30NativeChern.RawChoice
