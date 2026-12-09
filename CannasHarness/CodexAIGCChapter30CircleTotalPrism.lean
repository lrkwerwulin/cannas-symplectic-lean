import CannasHarness.CodexAIGCChapter30CircleTotalRefinement

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
namespace CechRefinement
variable {E B ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
variable {U : ι → Set B} {V : κ → Set B}

def totalPrism (r s : CechRefinement U V) (z : TotalTwo (E := E) U) :
    TotalOne (E := E) V :=
  ⟨fun i => (z.mixed (r.index i) (s.index i)).restrict
      (fun _ h => ⟨r.subset i h,s.subset i h⟩),
    fun i j =>
      ((z.c (r.index i) (s.index i) (s.index j)).restrict
        (fun _ h => ⟨⟨r.subset i h.1,s.subset i h.1⟩,s.subset j h.2⟩)).sub
      ((z.c (r.index i) (r.index j) (s.index j)).restrict
        (fun _ h => ⟨⟨r.subset i h.1,r.subset j h.2⟩,s.subset j h.2⟩))⟩

/-- Two choices of refinement index give total cocycles differing by the
actual prism coboundary, with restrictions to genuine intersections. -/
theorem totalPrism_coboundary (r s : CechRefinement U V)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (z : TotalTwo (E := E) U) (hz : z.IsClosed hU) :
    ((s.totalTwo z).difference (r.totalTwo z)).OverlapEq (totalD1 hV (r.totalPrism s z)) := by
  obtain ⟨_,hm,hc,hu⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · intro i x
    let i₀ := r.index i
    let i₁ := s.index i
    have hp : (x : B) ∈ U i₀ ∩ U i₁ := ⟨r.subset i x.property,s.subset i x.property⟩
    have he := hm i₀ i₁ ⟨x,hp⟩
    change (z.curv i₁).form x - (z.curv i₀).form x -
      (z.mixed i₀ i₁).form.exteriorDerivative x = 0 at he
    exact sub_eq_zero.mp he
  · intro i j x
    let i₀ := r.index i
    let i₁ := s.index i
    let j₀ := r.index j
    let j₁ := s.index j
    let a (u v : ι) := (z.mixed u v).form
    let c (u v w : ι) := (z.c u v w).form
    let y : B := x
    have hi₀ : y ∈ U i₀ := r.subset i x.property.1
    have hi₁ : y ∈ U i₁ := s.subset i x.property.1
    have hj₀ : y ∈ U j₀ := r.subset j x.property.2
    have hj₁ : y ∈ U j₁ := s.subset j x.property.2
    have h₁ := hc i₀ i₁ j₁ ⟨y,⟨⟨hi₀,hi₁⟩,hj₁⟩⟩
    have h₂ := hc i₀ j₀ j₁ ⟨y,⟨⟨hi₀,hj₀⟩,hj₁⟩⟩
    change a i₁ j₁ y - a i₀ j₁ y + a i₀ i₁ y +
      (c i₀ i₁ j₁).exteriorDerivative y = 0 at h₁
    change a j₀ j₁ y - a i₀ j₁ y + a i₀ j₀ y +
      (c i₀ j₀ j₁).exteriorDerivative y = 0 at h₂
    change a i₁ j₁ y - a i₀ j₀ y = a j₀ j₁ y - a i₀ i₁ y -
      (c i₀ i₁ j₁ - c i₀ j₀ j₁).exteriorDerivative y
    rw [exteriorDerivative_sub_at (c i₀ i₁ j₁) (c i₀ j₀ j₁) y
      ((z.c i₀ i₁ j₁).differentiableAt (((hU i₀).inter (hU i₁)).inter (hU j₁)) ⟨y,⟨⟨hi₀,hi₁⟩,hj₁⟩⟩)
      ((z.c i₀ j₀ j₁).differentiableAt (((hU i₀).inter (hU j₀)).inter (hU j₁)) ⟨y,⟨⟨hi₀,hj₀⟩,hj₁⟩⟩)]
    calc
      _ = (a j₀ j₁ y - a i₀ i₁ y -
        ((c i₀ i₁ j₁).exteriorDerivative y - (c i₀ j₀ j₁).exteriorDerivative y)) +
        ((a i₁ j₁ y - a i₀ j₁ y + a i₀ i₁ y + (c i₀ i₁ j₁).exteriorDerivative y) -
        (a j₀ j₁ y - a i₀ j₁ y + a i₀ j₀ y + (c i₀ j₀ j₁).exteriorDerivative y)) := by abel
      _ = _ := by simp only [h₁,h₂,sub_self,add_zero]
  · intro i j k x
    let i₀ := r.index i
    let i₁ := s.index i
    let j₀ := r.index j
    let j₁ := s.index j
    let k₀ := r.index k
    let k₁ := s.index k
    let y : B := x
    let c (u v w : ι) := (z.c u v w).form y
    have hi₀ : y ∈ U i₀ := r.subset i x.property.1.1
    have hi₁ : y ∈ U i₁ := s.subset i x.property.1.1
    have hj₀ : y ∈ U j₀ := r.subset j x.property.1.2
    have hj₁ : y ∈ U j₁ := s.subset j x.property.1.2
    have hk₀ : y ∈ U k₀ := r.subset k x.property.2
    have hk₁ : y ∈ U k₁ := s.subset k x.property.2
    have h₁ := hu i₀ i₁ j₁ k₁ ⟨y,⟨⟨⟨hi₀,hi₁⟩,hj₁⟩,hk₁⟩⟩
    have h₂ := hu i₀ j₀ j₁ k₁ ⟨y,⟨⟨⟨hi₀,hj₀⟩,hj₁⟩,hk₁⟩⟩
    have h₃ := hu i₀ j₀ k₀ k₁ ⟨y,⟨⟨⟨hi₀,hj₀⟩,hk₀⟩,hk₁⟩⟩
    change c i₁ j₁ k₁ - c i₀ j₁ k₁ + c i₀ i₁ k₁ - c i₀ i₁ j₁ = 0 at h₁
    change c j₀ j₁ k₁ - c i₀ j₁ k₁ + c i₀ j₀ k₁ - c i₀ j₀ j₁ = 0 at h₂
    change c j₀ k₀ k₁ - c i₀ k₀ k₁ + c i₀ j₀ k₁ - c i₀ j₀ k₀ = 0 at h₃
    change c i₁ j₁ k₁ - c i₀ j₀ k₀ =
      (c j₀ j₁ k₁ - c j₀ k₀ k₁) - (c i₀ i₁ k₁ - c i₀ k₀ k₁) +
        (c i₀ i₁ j₁ - c i₀ j₀ j₁)
    calc
      _ = ((c j₀ j₁ k₁ - c j₀ k₀ k₁) - (c i₀ i₁ k₁ - c i₀ k₀ k₁) +
        (c i₀ i₁ j₁ - c i₀ j₀ j₁)) +
        ((c i₁ j₁ k₁ - c i₀ j₁ k₁ + c i₀ i₁ k₁ - c i₀ i₁ j₁) -
        (c j₀ j₁ k₁ - c i₀ j₁ k₁ + c i₀ j₀ k₁ - c i₀ j₀ j₁) +
        (c j₀ k₀ k₁ - c i₀ k₀ k₁ + c i₀ j₀ k₁ - c i₀ j₀ k₀)) := by abel
      _ = _ := by simp only [h₁,h₂,h₃,sub_self,add_zero]

theorem totalH2_index_independence (r s : CechRefinement U V)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (a : FixedCoverTotalH2 (E := E) hU) :
    s.totalH2 hU hV a = r.totalH2 hU hV a := by
  induction a using Quotient.inductionOn with
  | h z =>
    apply Quotient.sound
    exact ⟨r.totalPrism s z.val,totalPrism_coboundary r s hU hV z.val z.property⟩

#print axioms totalPrism_coboundary
#print axioms totalH2_index_independence
end CechRefinement
end CannasHarness.Smooth.Ch30Chern

