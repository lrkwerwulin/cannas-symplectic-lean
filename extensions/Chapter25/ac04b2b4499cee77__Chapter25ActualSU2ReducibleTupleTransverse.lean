import CannasHarness.Chapter25ActualSU2DiagonalCentralizer
import Mathlib.Tactic.Group

/-! Actual matrix SU(2) acts on the literal genus-three presentation
tuples. The diagonal tuple has the torus as its stabilizer; its action
on the off-diagonal real plane is the doubled circle phase. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open ComplexConjugate
namespace CannasHarness.Smooth.Ch25SU2

def offDiagonalSkew (w : ℂ) : Matrix2 := !![0,w;-conj w,0]

theorem offDiagonalSkew_image_iff (M : Matrix2) :
    (∃ w : ℂ, offDiagonalSkew w = M) ↔ M 0 0 = 0 ∧ M 1 1 = 0 ∧ star M = -M := by
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨rfl,rfl,?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [offDiagonalSkew]
  · rintro ⟨h₀,h₁,hs⟩
    have hc : conj (M 1 0) = -M 0 1 := by
      have hq := congrArg (fun a : Matrix2 => a 0 1) hs
      simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
        Complex.star_def,Matrix.neg_apply] using hq
    have he : M 1 0 = -conj (M 0 1) := by simpa using congrArg (fun x : ℂ => conj x) hc
    refine ⟨M 0 1,Matrix.ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact h₀.symm
    · rfl
    · exact he.symm
    · exact h₁.symm

theorem offDiagonalSkew_add (w v : ℂ) :
    offDiagonalSkew (w+v) = offDiagonalSkew w + offDiagonalSkew v := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [offDiagonalSkew,Matrix.add_apply]
  ring

theorem offDiagonalSkew_real_smul (a : ℝ) (w : ℂ) :
    offDiagonalSkew (a • w) = a • offDiagonalSkew w := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [offDiagonalSkew,Matrix.smul_apply,
    Complex.real_smul]

theorem offDiagonalSkew_injective : Function.Injective offDiagonalSkew := by
  intro w v h
  exact congrArg (fun a : Matrix2 => a 0 1) h

def offDiagonalSkewLinear : ℂ →ₗ[ℝ] Matrix2 where
  toFun := offDiagonalSkew
  map_add' := offDiagonalSkew_add
  map_smul' := offDiagonalSkew_real_smul

theorem offDiagonalSkew_trace_zero (w : ℂ) : Matrix.trace (offDiagonalSkew w) = 0 := by
  simp [Matrix.trace,Fin.sum_univ_two,offDiagonalSkew]

theorem stockSU2_diagonal_conjugates_transverse (z : Circle) (w : ℂ) :
    (stockCircleTorus z).val * offDiagonalSkew w * ((stockCircleTorus z)⁻¹).val =
      offDiagonalSkew ((z : ℂ)^2*w) := by
  rw [← map_inv stockCircleTorus]
  change phaseDiagonal z * offDiagonalSkew w * phaseDiagonal z⁻¹ =
    offDiagonalSkew ((z : ℂ)^2*w)
  have hc : conj (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := (Circle.coe_inv_eq_conj z).symm
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,phaseDiagonalEntries,
      offDiagonalSkew,map_mul,map_pow,hc] <;> ring

abbrev SurfacePresentationTuple3 := Fin 3 → SU2 × SU2

def su2PairCommutator (p : SU2 × SU2) : SU2 := p.1*p.2*p.1⁻¹*p.2⁻¹

def genusThreeCommRelator (t : SurfacePresentationTuple3) : SU2 :=
  su2PairCommutator (t 0)*su2PairCommutator (t 1)*su2PairCommutator (t 2)

abbrev GenusThreePresentationLevel := {t : SurfacePresentationTuple3 // genusThreeCommRelator t = 1}

def conjugateSU2 (g x : SU2) : SU2 := g*x*g⁻¹

private theorem conjugateSU2_one (g : SU2) : conjugateSU2 g 1 = 1 := by
  simp [conjugateSU2]

private theorem conjugateSU2_mul (g x y : SU2) :
    conjugateSU2 g (x*y) = conjugateSU2 g x * conjugateSU2 g y := by
  unfold conjugateSU2
  group

private theorem conjugates_pair_commutator (g : SU2) (p : SU2 × SU2) :
    su2PairCommutator (conjugateSU2 g p.1,conjugateSU2 g p.2) =
      conjugateSU2 g (su2PairCommutator p) := by
  unfold su2PairCommutator conjugateSU2
  group

private theorem simultaneousConj_one (x : SU2) : conjugateSU2 1 x = x := by
  simp [conjugateSU2]

private theorem simultaneousConj_mul (g h x : SU2) :
    conjugateSU2 (g*h) x = conjugateSU2 g (conjugateSU2 h x) := by
  unfold conjugateSU2
  group

def genusThreeConjugation (g : SU2) (t : GenusThreePresentationLevel) :
    GenusThreePresentationLevel :=
  ⟨fun i => (conjugateSU2 g (t.val i).1,conjugateSU2 g (t.val i).2),by
    simp only [genusThreeCommRelator,conjugates_pair_commutator,← conjugateSU2_mul]
    exact (congrArg (conjugateSU2 g) t.property).trans (conjugateSU2_one g)⟩

instance genusThreePresentationAction : MulAction SU2 GenusThreePresentationLevel where
  smul := genusThreeConjugation
  one_smul t := Subtype.ext (funext fun i =>
    Prod.ext (simultaneousConj_one (t.val i).1) (simultaneousConj_one (t.val i).2))
  mul_smul g h t := Subtype.ext (funext fun i =>
    Prod.ext (simultaneousConj_mul g h (t.val i).1) (simultaneousConj_mul g h (t.val i).2))

/-- One nontrivial diagonal generator and five actual identity generators. -/
def diagonalGenusThreeTuple (z : Circle) : GenusThreePresentationLevel :=
  ⟨fun i => if i=0 then (stockCircleTorus z,1) else (1,1),by
    simp [genusThreeCommRelator,su2PairCommutator]⟩

theorem diagonalGenusThreeTuple_preserves_first_axis (z : Circle) (i : Fin 3) :
    ((diagonalGenusThreeTuple z).val i).1.val 1 0 = 0 ∧
      ((diagonalGenusThreeTuple z).val i).2.val 1 0 = 0 := by
  by_cases hi : i=0 <;>
    simp [diagonalGenusThreeTuple,hi,stockCircleTorus,phaseDiagonal]

theorem diagonalGenusThreeTuple_stabilizer (z : Circle) (hz : z^2 ≠ 1) (g : SU2) :
    g • diagonalGenusThreeTuple z = diagonalGenusThreeTuple z ↔
      ∃ w : Circle, g = stockCircleTorus w := by
  constructor
  · intro he
    have h := congrArg (fun t : GenusThreePresentationLevel => (t.val 0).1) he
    change conjugateSU2 g (stockCircleTorus z) = stockCircleTorus z at h
    exact (stockSU2_diag_centralizer z hz g).mp (mul_inv_eq_iff_eq_mul.mp h)
  · intro h
    have hc := (stockSU2_diag_centralizer z hz g).mpr h
    have hd : conjugateSU2 g (stockCircleTorus z) = stockCircleTorus z :=
      mul_inv_eq_iff_eq_mul.mpr hc.eq
    apply Subtype.ext
    funext i
    change (conjugateSU2 g ((diagonalGenusThreeTuple z).val i).1,
        conjugateSU2 g ((diagonalGenusThreeTuple z).val i).2) = (diagonalGenusThreeTuple z).val i
    by_cases hi : i=0 <;> simp [diagonalGenusThreeTuple,hi,hd,conjugateSU2_one]

def stockWeylMatrix : SU2 :=
  ⟨!![0,1;-1,0],by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_,?_⟩
    · apply Matrix.mem_unitaryGroup_iff.mpr
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply]
    · simp [Matrix.det_fin_two_of]⟩

theorem diagonalGenusThreeTuple_noncentral (z : Circle) (hz : z^2 ≠ 1) :
    stockWeylMatrix • diagonalGenusThreeTuple z ≠ diagonalGenusThreeTuple z := by
  intro h
  obtain ⟨w,hw⟩ := (diagonalGenusThreeTuple_stabilizer z hz stockWeylMatrix).mp h
  have he := congrArg (fun a : SU2 => a.val 0 1) hw
  simp [stockWeylMatrix,stockCircleTorus,phaseDiagonal] at he

def quarterPhase : Circle :=
  ⟨Complex.I,by
    change Complex.I ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,Complex.norm_I]⟩

theorem quarterPhase_sq_ne_one : quarterPhase^2 ≠ 1 := by
  intro h
  have he := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num [quarterPhase,Complex.I_sq] at he

theorem quarterPhase_tuple_is_noncentral :
    stockWeylMatrix • diagonalGenusThreeTuple quarterPhase ≠ diagonalGenusThreeTuple quarterPhase :=
  diagonalGenusThreeTuple_noncentral quarterPhase quarterPhase_sq_ne_one

#print axioms offDiagonalSkew_image_iff
#print axioms offDiagonalSkew_trace_zero
#print axioms offDiagonalSkew_real_smul
#print axioms offDiagonalSkew_injective
#print axioms stockSU2_diagonal_conjugates_transverse
#print axioms genusThreePresentationAction
#print axioms diagonalGenusThreeTuple_preserves_first_axis
#print axioms diagonalGenusThreeTuple_stabilizer
#print axioms diagonalGenusThreeTuple_noncentral
#print axioms quarterPhase_tuple_is_noncentral
end CannasHarness.Smooth.Ch25SU2
