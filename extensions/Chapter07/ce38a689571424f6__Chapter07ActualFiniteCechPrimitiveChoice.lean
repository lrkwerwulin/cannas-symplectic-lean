import CannasHarness.Chapter07FiniteCechSmoothRangeLift

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Chapter07ActualFiniteCechPrimitiveChoice
open Chapter07FiniteCechSmoothRangeLift
variable {ι M X : Type*} [Fintype ι]

/-- The actual nerve of a finite cover: only nonempty pair intersections are cochains. -/
def Edge (U : ι → Set M) := {e : ι × ι // (U e.1 ∩ U e.2).Nonempty}

/-- The same actual cover's nonempty triple intersections. Repetitions are allowed,
as in the unnormalized Čech complex. -/
def Triangle (U : ι → Set M) :=
  {t : ι × ι × ι // (U t.1 ∩ U t.2.1 ∩ U t.2.2).Nonempty}

instance edgeFintype (U : ι → Set M) : Fintype (Edge U) := by
  classical
  unfold Edge
  exact Fintype.ofFinite _

instance triangleFintype (U : ι → Set M) : Fintype (Triangle U) := by
  classical
  unfold Triangle
  exact Fintype.ofFinite _

def face01 (U : ι → Set M) (t : Triangle U) : Edge U :=
  ⟨(t.1.1,t.1.2.1),by
    obtain ⟨p,hp⟩:=t.2
    exact ⟨p,hp.1⟩⟩
def face02 (U : ι → Set M) (t : Triangle U) : Edge U :=
  ⟨(t.1.1,t.1.2.2),by
    obtain ⟨p,hp⟩:=t.2
    exact ⟨p,hp.1.1,hp.2⟩⟩
def face12 (U : ι → Set M) (t : Triangle U) : Edge U :=
  ⟨(t.1.2.1,t.1.2.2),by
    obtain ⟨p,hp⟩:=t.2
    exact ⟨p,hp.1.2,hp.2⟩⟩

/-- Literal coboundary of vertex constants on the actual overlap nerve. -/
def deltaZero (U : ι → Set M) : (ι → ℝ) →L[ℝ] (Edge U → ℝ) :=
  ({ toFun := fun a e => a e.1.2 - a e.1.1
     map_add' := by intros; ext e; simp only [Pi.add_apply]; ring
     map_smul' := by intros; ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
    (ι → ℝ) →ₗ[ℝ] (Edge U → ℝ)).toContinuousLinearMap

/-- Literal Čech obstruction matrix on triple intersections. It is fixed in time. -/
def deltaOne (U : ι → Set M) : (Edge U → ℝ) →L[ℝ] (Triangle U → ℝ) :=
  ({ toFun := fun a t => a (face12 U t)-a (face02 U t)+a (face01 U t)
     map_add' := by intros; ext t; simp only [Pi.add_apply]; ring
     map_smul' := by intros; ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
    (Edge U → ℝ) →ₗ[ℝ] (Triangle U → ℝ)).toContinuousLinearMap

@[simp] theorem deltaOne_deltaZero (U : ι → Set M) (a : ι → ℝ) :
    deltaOne U (deltaZero U a) = 0 := by
  ext t
  change (a t.1.2.2-a t.1.2.1)-(a t.1.2.2-a t.1.1)+(a t.1.2.1-a t.1.1)=0
  ring

/-- Constructed finite cochain correction used in the smooth-primitives step of
Moser II. This is NOT a chosen pointwise family and not an assumed continuous split. -/
def correction (U : ι → Set M) : (Triangle U → ℝ) →L[ℝ] (Edge U → ℝ) :=
  solve (deltaOne U)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise triviality of the actual finite Čech obstruction, plus genuine
joint smoothness of its scalar coefficients, yields one jointly smooth
constructed correction family with the literal original coboundary. -/
theorem smooth_correction_of_pointwise_exact {s : Set X} (U : ι → Set M)
    (c : X → Triangle U → ℝ)
    (hc : ∀ t : Triangle U, ContDiffOn ℝ ∞ (fun x => c x t) s)
    (hex : ∀ x ∈ s, ∃ b : Edge U → ℝ,
      ∀ t : Triangle U, b (face12 U t)-b (face02 U t)+b (face01 U t)=c x t) :
    (∀ e : Edge U, ContDiffOn ℝ ∞ (fun x => correction U (c x) e) s) ∧
    ∀ x ∈ s, ∀ t : Triangle U,
      correction U (c x) (face12 U t)-correction U (c x) (face02 U t)+
        correction U (c x) (face01 U t)=c x t := by
  have hC : ContDiffOn ℝ ∞ c s := contDiffOn_pi.mpr hc
  have hs := smooth_family_lift (deltaOne U) hC (by
    intro x hx
    obtain ⟨b,hb⟩:=hex x hx
    exact ⟨b,funext hb⟩)
  refine ⟨contDiffOn_pi.mp hs.1,?_⟩
  intro x hx t
  exact congrFun (hs.2 x hx) t

/-- Subtracting the constructed constants kills the literal triple obstruction. -/
theorem corrected_cocycle (U : ι → Set M) (f : Edge U → ℝ)
    (c : Triangle U → ℝ) (hf : deltaOne U f=c) :
    deltaOne U (f-correction U c)=0 := by
  rw [map_sub,hf]
  have h := solve_eq (deltaOne U) (show c∈(deltaOne U).range from ⟨f,hf⟩)
  change c-deltaOne U (solve (deltaOne U) c)=0
  rw [h,sub_self]

#print axioms deltaOne_deltaZero
#print axioms smooth_correction_of_pointwise_exact
#print axioms corrected_cocycle
end CannasHarness.Chapter07ActualFiniteCechPrimitiveChoice
