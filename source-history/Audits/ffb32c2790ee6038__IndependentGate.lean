import CannasHarness.Chapter07ActualFiniteCechPrimitiveChoice
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff
open CannasHarness.Chapter07ActualFiniteCechPrimitiveChoice
open CannasHarness.Chapter07FiniteCechSmoothRangeLift
namespace CannasHarness.Chapter07FiniteCechRawGate

variable {ι M X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Literal scalar-coefficient equations, with no supplied smooth primitive family. -/
theorem literal_smooth_overlap_correction (U : ι → Set M) (s : Set X)
    (c : X → Triangle U → ℝ)
    (hc : ∀ t, ContDiffOn ℝ ∞ (fun x => c x t) s)
    (he : ∀ x∈s, ∃ b : Edge U → ℝ, ∀ t,
      b (face12 U t)-b (face02 U t)+b (face01 U t)=c x t) :
    ∃ b : X → Edge U → ℝ,
      (∀ e,ContDiffOn ℝ ∞ (fun x=>b x e) s) ∧
      ∀ x∈s, ∀ t, b x (face12 U t)-b x (face02 U t)+b x (face01 U t)=c x t := by
  exact ⟨fun x=>correction U (c x),smooth_correction_of_pointwise_exact U c hc he⟩

/-- The finite-cover obstruction is real: the construction does not claim every
cochain is a coboundary. Four complements give the actual tetrahedron boundary nerve. -/
def tetraCover (i : Fin 4) : Set (Fin 4) := {p | p≠i}
def t012 : Triangle tetraCover := ⟨(0,1,2),⟨3,by simp [tetraCover]⟩⟩
def t013 : Triangle tetraCover := ⟨(0,1,3),⟨2,by simp [tetraCover]⟩⟩
def t023 : Triangle tetraCover := ⟨(0,2,3),⟨1,by simp [tetraCover]⟩⟩
def t123 : Triangle tetraCover := ⟨(1,2,3),⟨0,by simp [tetraCover]⟩⟩

theorem tetraCover_is_cover : (Set.univ : Set (Fin 4)) ⊆ ⋃ i, tetraCover i := by
  intro p _
  fin_cases p <;> simp [tetraCover,Set.mem_iUnion] <;> decide

theorem tetra_coboundary_relation (b : Edge tetraCover → ℝ) :
    deltaOne tetraCover b t123-deltaOne tetraCover b t023+
      deltaOne tetraCover b t013-deltaOne tetraCover b t012=0 := by
  change (b ⟨(2,3),_⟩-b ⟨(1,3),_⟩+b ⟨(1,2),_⟩)-
    (b ⟨(2,3),_⟩-b ⟨(0,3),_⟩+b ⟨(0,2),_⟩)+
    (b ⟨(1,3),_⟩-b ⟨(0,3),_⟩+b ⟨(0,1),_⟩)-
    (b ⟨(1,2),_⟩-b ⟨(0,2),_⟩+b ⟨(0,1),_⟩)=0
  ring

def incompatible : Triangle tetraCover → ℝ := by
  classical
  exact fun t=>if t.val=(1,2,3) then 1 else 0

theorem incompatible_not_in_range : incompatible ∉ (deltaOne tetraCover).range := by
  rintro ⟨b,hb⟩
  have h:=tetra_coboundary_relation b
  change deltaOne tetraCover b=incompatible at hb
  rw [hb] at h
  norm_num [incompatible,t123,t023,t013,t012] at h

#print axioms literal_smooth_overlap_correction
#print axioms tetraCover_is_cover
#print axioms tetra_coboundary_relation
#print axioms incompatible_not_in_range
#print axioms smooth_family_lift
#print axioms hasFDerivAt_solution
#print axioms solve_normalization
#print axioms deltaOne_deltaZero
end CannasHarness.Chapter07FiniteCechRawGate
