import CannasHarness.Chapter28ActualMatchedComplexSliceReindex
import CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
import Mathlib.Algebra.BigOperators.Pi
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter28ActualEmbeddedStabilizerCharacterComparison
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex

variable {n : ℕ} {I J K : Type}
local notation "G" => (Fin n→Circle)
local notation "A" => (I→Circle)
variable (F : ((I⊕J)→Circle)≃*(Fin n→Circle)) (H : Subgroup (Fin n→Circle))
variable (hH : range (fun z : I→Circle↦F (stockLeftCirclePart z))=(H:Set (Fin n→Circle)))

/-- The marked active stock factor maps to the identical actual
embedded stabilizer subgroup, not just to an isomorphic torus. -/
def actualMarkedEmbeddedStabilizerHom : A→*H where
  toFun z := ⟨F (stockLeftCirclePart z), by
    change F (stockLeftCirclePart z)∈(H:Set G)
    rw [←hH]
    exact ⟨z,rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    have e : stockLeftCirclePart (J:=J) (1:A)=1 := by
      funext k
      cases k <;> rfl
    change F (stockLeftCirclePart (1:A))=1
    rw [e,map_one]
  map_mul' z w := by
    apply Subtype.ext
    have e : stockLeftCirclePart (J:=J) (z*w)=stockLeftCirclePart z*stockLeftCirclePart w := by
      funext k
      cases k
      · rfl
      · exact (one_mul (1:Circle)).symm
    change F (stockLeftCirclePart (z*w))=F (stockLeftCirclePart z)*F (stockLeftCirclePart w)
    rw [e,map_mul]

theorem actualMarkedEmbeddedStabilizerHom_bijective :
    Bijective (actualMarkedEmbeddedStabilizerHom F H hH) := by
  constructor
  · intro z w h
    have h0 : F (stockLeftCirclePart z)=F (stockLeftCirclePart w) := congrArg Subtype.val h
    have h1 := F.injective h0
    exact funext (fun i↦congrFun h1 (Sum.inl i))
  · intro z
    have h : z.val∈range (fun x : A↦F (stockLeftCirclePart x)) := by
      rw [hH]
      exact z.property
    obtain ⟨a,ha⟩ := h
    exact ⟨a,Subtype.ext ha⟩

def actualMarkedEmbeddedStabilizerIso : A≃*H :=
  MulEquiv.ofBijective (actualMarkedEmbeddedStabilizerHom F H hH)
    (actualMarkedEmbeddedStabilizerHom_bijective F H hH)

theorem actualMarkedEmbeddedStabilizerIso_val (z : A) :
    (actualMarkedEmbeddedStabilizerIso F H hH z).val=F (stockLeftCirclePart z) := rfl

variable [Fintype I] [DecidableEq I]

/-- Exact period-one primitive circle calibration determines the
whole actual embedded stabilizer character. Agreement along a
primitive circle is used for all its elements via the genuine
circle logarithm and finite coordinate-product expansion. -/
theorem actualMarkedEmbeddedCharacter_eq_of_primitivePhases
    (k : I) (χ : H→*Circle)
    (hχ : ∀ i : I,∀ t : ℝ,
      χ (actualMarkedEmbeddedStabilizerIso F H hH (Pi.mulSingle i (Circle.exp (2*Real.pi*t))))=
        Pi.mulSingle (M:=fun _ : I↦Circle) i (Circle.exp (2*Real.pi*t)) k) :
    ∀ g : H,χ g=(actualMarkedEmbeddedStabilizerIso F H hH).symm g k := by
  let e := actualMarkedEmbeddedStabilizerIso F H hH
  have hC (i : I) (z : Circle) : χ (e (Pi.mulSingle i z))=(Pi.mulSingle (M:=fun _ : I↦Circle) i z) k := by
    let t := Complex.arg (z:ℂ)/(2*Real.pi)
    have ha : Circle.exp (2*Real.pi*t)=z := by
      change Circle.exp (2*Real.pi*(Complex.arg (z:ℂ)/(2*Real.pi)))=z
      have he : 2*Real.pi*(Complex.arg (z:ℂ)/(2*Real.pi))=Complex.arg (z:ℂ) := by
        field_simp [Real.pi_ne_zero]
      rw [he,Circle.exp_arg]
    simpa only [e,ha] using hχ i t
  intro g
  obtain ⟨z,rfl⟩ := e.surjective g
  change χ (e z)=e.symm (e z) k
  rw [e.symm_apply_apply]
  calc
    χ (e z)=χ (e (∏ i,Pi.mulSingle i (z i))) :=
      congrArg (fun z : A↦χ (e z)) (Finset.univ_prod_mulSingle z).symm
    _=∏ i,χ (e (Pi.mulSingle i (z i))) := by rw [map_prod,map_prod]
    _=∏ i,(Pi.mulSingle (M:=fun _ : I↦Circle) i (z i)) k :=
      Finset.prod_congr rfl (fun i _↦hC i (z i))
    _=z k := Fintype.prod_pi_mulSingle k z

/-- Once the genuine primitive phase calibrations are aligned by
the actual reindexing, the original and comparison characters
agree on every element of the SAME embedded full stabilizer. -/
theorem actualMarkedEmbeddedCharacters_reindex_of_primitivePhases
    (e : K≃I) (χ : I→H→*Circle) (ψ : K→H→*Circle)
    (hχ : ∀ (k i : I)(t : ℝ),
      χ k (actualMarkedEmbeddedStabilizerIso F H hH (Pi.mulSingle i (Circle.exp (2*Real.pi*t))))=
        Pi.mulSingle (M:=fun _ : I↦Circle) i (Circle.exp (2*Real.pi*t)) k)
    (hψ : ∀ (k : K)(i : I)(t : ℝ),
      ψ k (actualMarkedEmbeddedStabilizerIso F H hH (Pi.mulSingle i (Circle.exp (2*Real.pi*t))))=
        Pi.mulSingle (M:=fun _ : I↦Circle) i (Circle.exp (2*Real.pi*t)) (e k)) :
    ∀ k,ψ k=χ (e k) := by
  intro k
  apply MonoidHom.ext
  intro g
  exact (actualMarkedEmbeddedCharacter_eq_of_primitivePhases F H hH (e k) (ψ k) (hψ k) g).trans
    (actualMarkedEmbeddedCharacter_eq_of_primitivePhases F H hH (e k) (χ (e k)) (hχ (e k)) g).symm

end CannasHarness.Chapter28ActualEmbeddedStabilizerCharacterComparison
