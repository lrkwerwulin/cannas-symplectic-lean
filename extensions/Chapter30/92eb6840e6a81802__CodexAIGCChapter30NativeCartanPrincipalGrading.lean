import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalRetract

/-! Homework 23(2c): total degree on the split polynomial comparison.
The scalar variable and curvature both have degree two; the connection
contributes one degree in the second component. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {R A V : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Genuine homogeneous cochains, with one condition for each coefficient. -/
def polyGrade (g : ℤ → Submodule R A) (j : ℤ) : Submodule R (PolyCoeff A) where
  carrier := {p | ∀ n : ℕ, p n ∈ g (j - 2*(n : ℤ))}
  zero_mem' := fun n => (g (j - 2*(n : ℤ))).zero_mem
  add_mem' := fun ha hb n => (g (j - 2*(n : ℤ))).add_mem (ha n) (hb n)
  smul_mem' := fun c _ hp n => (g (j - 2*(n : ℤ))).smul_mem c (hp n)

theorem single_mem_polyGrade (g : ℤ → Submodule R A) (j : ℤ) (n : ℕ) (v : A)
    (h : v ∈ g (j - 2*(n : ℤ))) : Finsupp.single n v ∈ polyGrade g j := by
  change ∀ m : ℕ, Finsupp.single n v m ∈ g (j - 2*(m : ℤ))
  intro m
  by_cases hmn : n = m
  · subst m; simpa using h
  · rw [Finsupp.single_eq_of_ne (Ne.symm hmn)]
    exact Submodule.zero_mem _

private theorem linear_hom_pres (g : ℤ → Submodule R A) (j : ℤ) (q : Submodule R V)
    (L : PolyCoeff A →ₗ[R] V)
    (h : ∀ (n : ℕ) a, a ∈ g (j - 2*(n : ℤ)) → L (Finsupp.single n a) ∈ q)
    {p : PolyCoeff A} (hp : p ∈ polyGrade g j) : L p ∈ q := by
  have he : L p = ∑ i ∈ p.support, L (Finsupp.single i (p i)) := by
    conv_lhs => rw [← Finsupp.sum_single p, Finsupp.sum, map_sum]
  rw [he]
  exact q.sum_mem (fun i _ => h i (p i) (hp i))

theorem coeffMap_pres_grade (g : ℤ → Submodule R A) (h : ℤ → Submodule R V) (s j : ℤ)
    (f : A →ₗ[R] V) (hf : ∀ n a, a ∈ g n → f a ∈ h (n+s))
    {p : PolyCoeff A} (hp : p ∈ polyGrade g j) :
    coeffMap f p ∈ polyGrade h (j+s) := by
  apply linear_hom_pres g j (polyGrade h (j+s)) (coeffMap f) ?_ hp
  intro n a ha
  rw [coeffMap_mono]
  apply single_mem_polyGrade
  convert hf _ a ha using 1
  congr 1
  omega

theorem mulXL_pres_grade (g : ℤ → Submodule R A) (j : ℤ)
    {p : PolyCoeff A} (hp : p ∈ polyGrade g j) : mulXL (R := R) p ∈ polyGrade g (j+2) := by
  apply linear_hom_pres g j (polyGrade g (j+2)) mulXL ?_ hp
  intro n a ha
  rw [mulXL_mono]
  apply single_mem_polyGrade
  convert ha using 1
  congr 1
  omega

theorem curvaturePower_pres_grade (g : ℤ → Submodule R A) (F : A →ₗ[R] A)
    (hf : ∀ j a, a ∈ g j → F a ∈ g (j+2)) (n : ℕ) (j : ℤ)
    (a : A) (ha : a ∈ g j) : curvaturePower F n a ∈ g (j+2*(n : ℤ)) := by
  induction n generalizing j a with
  | zero => simpa [curvaturePower] using ha
  | succ n ih =>
    change curvaturePower F n (F a) ∈ g _
    convert ih (j+2) (F a) (hf j a ha) using 1
    congr 1
    omega

theorem substitute_pres_grade (g : ℤ → Submodule R A) (F : A →ₗ[R] A)
    (hf : ∀ j a, a ∈ g j → F a ∈ g (j+2)) (j : ℤ)
    {p : PolyCoeff A} (hp : p ∈ polyGrade g j) : substitute F p ∈ g j := by
  apply linear_hom_pres g j (g j) (substitute F) ?_ hp
  intro n a ha
  rw [substitute_mono]
  convert curvaturePower_pres_grade g F hf n _ a ha using 1
  congr 1
  omega

theorem divMonomial_pres_grade (g : ℤ → Submodule R A) (F : A →ₗ[R] A)
    (hf : ∀ j a, a ∈ g j → F a ∈ g (j+2)) (n : ℕ) (j : ℤ)
    (a : A) (ha : a ∈ g (j-2*(n : ℤ))) : divMonomial F n a ∈ polyGrade g (j-2) := by
  induction n generalizing a with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    change Finsupp.single n a + divMonomial F n (F a) ∈ polyGrade g (j-2)
    apply Submodule.add_mem
    · apply single_mem_polyGrade
      convert ha using 1
      congr 1
      omega
    · apply ih
      convert hf _ a ha using 1
      congr 1
      omega

theorem divide_pres_grade (g : ℤ → Submodule R A) (F : A →ₗ[R] A)
    (hf : ∀ j a, a ∈ g j → F a ∈ g (j+2)) (j : ℤ)
    {p : PolyCoeff A} (hp : p ∈ polyGrade g j) : divideXSub F p ∈ polyGrade g (j-2) := by
  apply linear_hom_pres g j (polyGrade g (j-2)) (divideXSub F) ?_ hp
  intro n a ha
  rw [divideXSub_mono]
  exact divMonomial_pres_grade g F hf n j a ha

def splitGrade (g : ℤ → Submodule R A) (j : ℤ) : Submodule R (SplitCartan A) :=
  (polyGrade g j).prod (polyGrade g (j-1))

theorem splitD_raises_grade (g : ℤ → Submodule R A) (d F : A →ₗ[R] A)
    (hd : ∀ j a, a ∈ g j → d a ∈ g (j+1))
    (hf : ∀ j a, a ∈ g j → F a ∈ g (j+2)) (j : ℤ)
    {p : SplitCartan A} (hp : p ∈ splitGrade g j) : splitD d F p ∈ splitGrade g (j+1) := by
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hb⟩ := hp
  change a ∈ polyGrade g j at ha
  change b ∈ polyGrade g (j-1) at hb
  have hdb := coeffMap_pres_grade g g 1 (j-1) d hd hb
  have hFb := coeffMap_pres_grade g g 2 (j-1) F hf hb
  have hXb := mulXL_pres_grade g (j-1) hb
  rw [splitD_apply]
  constructor
  · change coeffMap d a - (mulXL (R := R) b - coeffMap F b) ∈ polyGrade g (j+1)
    apply Submodule.sub_mem _ (coeffMap_pres_grade g g 1 j d hd ha)
    convert Submodule.sub_mem _ hXb hFb using 1
    congr 1
    omega
  · change -coeffMap d b ∈ polyGrade g (j+1-1)
    simpa using Submodule.neg_mem _ hdb

theorem splitH_lowers_grade (g : ℤ → Submodule R A) (F : A →ₗ[R] A)
    (hf : ∀ j a, a ∈ g j → F a ∈ g (j+2)) (j : ℤ)
    {p : SplitCartan A} (hp : p ∈ splitGrade g j) :
    splitHomotopy F p ∈ splitGrade g (j-1) := by
  rw [splitHomotopy_apply]
  refine ⟨Submodule.zero_mem _, ?_⟩
  have he : j-1-1 = j-2 := by omega
  exact he ▸ Submodule.neg_mem _ (divide_pres_grade g F hf j hp.1)

theorem splitIncl_pres_grade (g : ℤ → Submodule R A) (j : ℤ)
    {a : A} (ha : a ∈ g j) : splitIncl (R := R) a ∈ splitGrade g j := by
  rw [splitIncl_apply]
  exact ⟨single_mem_polyGrade g j 0 a (by simpa using ha), Submodule.zero_mem _⟩

theorem splitEval_pres_grade (g : ℤ → Submodule R A) (F : A →ₗ[R] A)
    (hf : ∀ j a, a ∈ g j → F a ∈ g (j+2)) (j : ℤ)
    {p : SplitCartan A} (hp : p ∈ splitGrade g j) : splitEval F p ∈ g j :=
  substitute_pres_grade g F hf j hp.1

end CannasHarness.Smooth.Ch30CartanPrincipal
