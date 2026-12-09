import CannasHarness.CodexAIGCChapter30CircleLocalDeRhamDifferential
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
variable {U : ι → Set B}

abbrev quad (U : ι → Set B) (i j k l : ι) := triple U i j k ∩ U l

structure OverlapForm (S : Set B) (k : ℕ) where
  form : Form E B k
  smooth : form.IsSmoothOn S

namespace OverlapForm
variable {S T : Set B} {k : ℕ}

def restrict (A : OverlapForm (E := E) S k) (h : T ⊆ S) :
    OverlapForm (E := E) T k :=
  ⟨A.form, fun p => (A.smooth p).mono (fun _ hx => ⟨hx.1,h hx.2⟩)⟩

def d (A : OverlapForm (E := E) S k) (hS : IsOpen S) :
    OverlapForm (E := E) S (k+1) :=
  ⟨A.form.exteriorDerivative, exteriorDerivative_smoothOn A.form hS A.smooth⟩

def add (A H : OverlapForm (E := E) S k) : OverlapForm (E := E) S k :=
  ⟨A.form + H.form, fun p => by
    have he : Form.inChart (A.form + H.form) p = Form.inChart A.form p + Form.inChart H.form p := by
      funext y
      apply ContinuousAlternatingMap.ext
      intro v
      rfl
    rw [he]
    exact (A.smooth p).add (H.smooth p)⟩

def sub (A H : OverlapForm (E := E) S k) : OverlapForm (E := E) S k :=
  ⟨A.form - H.form, fun p => by
    have he : Form.inChart (A.form - H.form) p = Form.inChart A.form p - Form.inChart H.form p := by
      funext y
      apply ContinuousAlternatingMap.ext
      intro v
      rfl
    rw [he]
    exact (A.smooth p).sub (H.smooth p)⟩

omit [IsManifold 𝓘(ℝ,E) ∞ B] in
theorem differentiableAt (A : OverlapForm (E := E) S k) (hS : IsOpen S) (x : S) :
    ChartDifferentiableAt A.form (x : B) := by
  let e := chartAt E (x : B)
  have hx : (x : B) ∈ e.source := mem_chart_source E (x : B)
  have hy : e x ∈ formChartDomain (E := E) S x :=
    ⟨e.map_source hx, by change e.symm (e x) ∈ S; rw [e.left_inv hx]; exact x.property⟩
  exact ((A.smooth x _ hy).contDiffAt ((formChartDomain_open hS (x : B)).mem_nhds hy)).differentiableAt (by simp)
end OverlapForm

abbrev PatchForms (U : ι → Set B) (k : ℕ) := ∀ i, OverlapForm (E := E) (U i) k
abbrev PairForms (U : ι → Set B) (k : ℕ) := ∀ i j, OverlapForm (E := E) (U i ∩ U j) k
abbrev TripleForms (U : ι → Set B) (k : ℕ) := ∀ i j l, OverlapForm (E := E) (triple U i j l) k
abbrev QuadForms (U : ι → Set B) (k : ℕ) := ∀ i j k' l, OverlapForm (E := E) (quad U i j k' l) k

def delta0 {k : ℕ} (a : PatchForms (E := E) U k) : PairForms (E := E) U k :=
  fun i j => ((a j).restrict inter_subset_right).sub ((a i).restrict inter_subset_left)

def delta1 {k : ℕ} (a : PairForms (E := E) U k) : TripleForms (E := E) U k :=
  fun i j l => (((a j l).restrict (fun _ h => ⟨h.1.2,h.2⟩)).sub
    ((a i l).restrict (fun _ h => ⟨h.1.1,h.2⟩))).add
    ((a i j).restrict inter_subset_left)

def delta2 {k : ℕ} (a : TripleForms (E := E) U k) : QuadForms (E := E) U k :=
  fun i j k' l =>
    ((((a j k' l).restrict (fun _ h => ⟨⟨h.1.1.2,h.1.2⟩,h.2⟩)).sub
      ((a i k' l).restrict (fun _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩))).add
      ((a i j l).restrict (fun _ h => ⟨h.1.1,h.2⟩))).sub
      ((a i j k').restrict inter_subset_left)

structure TotalOne (U : ι → Set B) where
  a : PatchForms (E := E) U 1
  f : PairForms (E := E) U 0

structure TotalTwo (U : ι → Set B) where
  curv : PatchForms (E := E) U 2
  mixed : PairForms (E := E) U 1
  c : TripleForms (E := E) U 0

structure TotalThree (U : ι → Set B) where
  curv : PatchForms (E := E) U 3
  mixed : PairForms (E := E) U 2
  c : TripleForms (E := E) U 1
  u : QuadForms (E := E) U 0

def totalD1 (hU : ∀ i, IsOpen (U i)) (z : TotalOne (E := E) U) : TotalTwo (E := E) U :=
  ⟨(fun i => (z.a i).d (hU i)),
   (fun i j => (delta0 z.a i j).sub ((z.f i j).d ((hU i).inter (hU j)))),
   delta1 z.f⟩

def totalD2 (hU : ∀ i, IsOpen (U i)) (z : TotalTwo (E := E) U) : TotalThree (E := E) U :=
  ⟨(fun i => (z.curv i).d (hU i)),
   (fun i j => (delta0 z.curv i j).sub ((z.mixed i j).d ((hU i).inter (hU j)))),
   (fun i j l => (delta1 z.mixed i j l).add ((z.c i j l).d (((hU i).inter (hU j)).inter (hU l)))),
   delta2 z.c⟩

/-- The four genuine overlap components of the total differential squared. -/
theorem totalD2_totalD1_zero (hU : ∀ i, IsOpen (U i)) (z : TotalOne (E := E) U) :
    let q := totalD2 hU (totalD1 hU z)
    (∀ i (x : U i), (q.curv i).form x = 0) ∧
    (∀ i j (x : ↥(U i ∩ U j)), (q.mixed i j).form x = 0) ∧
    (∀ i j l (x : triple U i j l), (q.c i j l).form x = 0) ∧
    (∀ i j k l (x : quad U i j k l), (q.u i j k l).form x = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x
    exact exteriorDerivative_sq_onOpen (z.a i).form (hU i) (z.a i).smooth x x.property
  · intro i j x
    let a := (z.a i).form
    let b := (z.a j).form
    let f := (z.f i j).form
    have ho := (hU i).inter (hU j)
    have h₁ := ((z.a j).restrict (T := U i ∩ U j) inter_subset_right).differentiableAt ho x
    have h₂ := ((z.a i).restrict (T := U i ∩ U j) inter_subset_left).differentiableAt ho x
    have h₃ := ((delta0 z.a i j).differentiableAt ho x)
    have h₄ := (((z.f i j).d ho).differentiableAt ho x)
    change b.exteriorDerivative x - a.exteriorDerivative x -
      (b - a - f.exteriorDerivative).exteriorDerivative x = 0
    rw [exteriorDerivative_sub_at (b-a) f.exteriorDerivative (x : B) h₃ h₄,
      exteriorDerivative_sub_at b a (x : B) h₁ h₂,
      exteriorDerivative_sq_onOpen f ho (z.f i j).smooth (x : B) x.property]
    simp
  · intro i j l x
    let a (s : ι) := (z.a s).form
    let f (s t : ι) := (z.f s t).form
    change ((a l - a j) x - (f j l).exteriorDerivative x) -
      ((a l - a i) x - (f i l).exteriorDerivative x) +
      ((a j - a i) x - (f i j).exteriorDerivative x) +
      (f j l - f i l + f i j).exteriorDerivative x = 0
    have hh := exteriorDerivative_cechDeltaOne_at (U := U) f
      (fun s t y => (z.f s t).differentiableAt ((hU s).inter (hU t)) y) i j l x
    rw [hh]
    simp only [Pi.sub_apply]
    abel
  · intro i j k l x
    dsimp [totalD1, totalD2, delta1, delta2, OverlapForm.add, OverlapForm.sub, OverlapForm.restrict]
    abel

#print axioms totalD2_totalD1_zero
end CannasHarness.Smooth.Ch30Chern
