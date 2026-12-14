import CannasHarness.HW23ContinuousExteriorTuple

/-! The continuous alternating maps are realized by homogeneous elements
of the original exterior algebra. The inverse is a finite sum of genuine
basis covector wedges, not a new type of forms. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
noncomputable section
open ExteriorAlgebra Set Set.powersetCard
open scoped BigOperators
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fibreInsert_ιMulti_zero (n : ℕ) (l : Module.Dual ℝ (Module.Dual ℝ E))
    (w : Fin n → Module.Dual ℝ E) (h : ∀ j, l (w j) = 0) :
    fibreInsert l (ιMulti ℝ n w) = 0 := by
  induction n with
  | zero =>
    rw [ιMulti_zero_apply,← map_one (algebraMap ℝ (EA (Module.Dual ℝ E)))]
    exact fibreInsert_scalar l 1
  | succ n ih =>
    rw [ιMulti_succ_apply,fibreInsert_mul,fibreInsert_gen,h 0,map_zero,zero_mul,zero_add,
      ih (Matrix.vecTail w) (fun j => h j.succ),mul_zero]

theorem exteriorTuple_ιMulti_missing (n : ℕ) (u : Fin n → E) (w : Fin n → Module.Dual ℝ E)
    (i : Fin n) (h : ∀ j, w j (u i) = 0) : evaluateExteriorTuple n u (ιMulti ℝ n w) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let A := exteriorTupleAlternating (n+1) (ιMulti ℝ (n+1) w)
    have hZ (v : Fin (n+1) → E) (hv : v 0 = u i) : A v = 0 := by
      change evaluateExteriorTuple n (Fin.tail v) (fibreInsert (evalVector (v 0))
        (ιMulti ℝ (n+1) w)) = 0
      rw [hv,fibreInsert_ιMulti_zero (n+1) (evalVector (u i)) w h,
        ← evaluateExteriorTupleLinear_apply,map_zero]
    by_cases hi : i = 0
    · exact hZ u (congrArg u hi.symm)
    · have hz := hZ (u ∘ Equiv.swap 0 i) (by simp)
      rw [A.map_swap u (Ne.symm hi),neg_eq_zero] at hz
      exact hz

theorem exteriorTuple_ιMulti_dual (n : ℕ) (u : Fin n → E) (w : Fin n → Module.Dual ℝ E)
    (h : ∀ i j, w j (u i) = if i = j then 1 else 0) :
    evaluateExteriorTuple n u (ιMulti ℝ n w) = 1 := by
  induction n with
  | zero => simp [evaluateExteriorTuple]
  | succ n ih =>
    change evaluateExteriorTuple n (Fin.tail u) (fibreInsert (evalVector (u 0))
      (ιMulti ℝ (n+1) w)) = 1
    have hTail : fibreInsert (evalVector (u 0)) (ιMulti ℝ n (Matrix.vecTail w)) = 0 :=
      fibreInsert_ιMulti_zero n _ _ (fun j => by
        change w j.succ (u 0) = 0
        rw [h,if_neg (Fin.succ_ne_zero j).symm])
    have hHead : evalVector (u 0) (w 0) = 1 := by
      change w 0 (u 0) = 1
      rw [h,if_pos rfl]
    rw [ιMulti_succ_apply,fibreInsert_mul,fibreInsert_gen,hHead,map_one,one_mul,
      hTail,mul_zero,add_zero]
    apply ih
    intro i j
    change w j.succ (u i.succ) = _
    rw [h]
    simp

variable [FiniteDimensional ℝ E]

abbrev exteriorIndices (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  Set.powersetCard (Fin (Module.finrank ℝ E)) n

def nativeBasisTuple (n : ℕ) (s : exteriorIndices E n) : Fin n → E :=
  modelFrame ∘ ofFinEmbEquiv.symm s

def nativeBasisWedge (n : ℕ) (s : exteriorIndices E n) : EA (Module.Dual ℝ E) :=
  ιMulti_family ℝ n (fun i => (modelCoframe i).toLinearMap) s

theorem nativeBasisWedge_degree (n : ℕ) (s : exteriorIndices E n) :
    nativeBasisWedge n s ∈ ⋀[ℝ]^n (Module.Dual ℝ E) :=
  ιMulti_range ℝ n ⟨_,rfl⟩

theorem exteriorTuple_nativeBasisWedge (n : ℕ) (s t : exteriorIndices E n) :
    evaluateExteriorTuple n (nativeBasisTuple n s) (nativeBasisWedge n t) =
      if s = t then 1 else 0 := by
  classical
  by_cases h : s = t
  · subst t
    rw [if_pos rfl]
    apply exteriorTuple_ιMulti_dual
    intro i j
    change (Module.finBasis ℝ E).coord (ofFinEmbEquiv.symm s j)
      ((Module.finBasis ℝ E) (ofFinEmbEquiv.symm s i)) = _
    rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    simp
  · rw [if_neg h]
    obtain ⟨i,his,hit⟩ := (exists_mem_notMem_iff_ne s t).mp h
    obtain ⟨k,rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr his
    apply exteriorTuple_ιMulti_missing _ _ _ k
    intro j
    change (Module.finBasis ℝ E).coord (ofFinEmbEquiv.symm t j)
      ((Module.finBasis ℝ E) (ofFinEmbEquiv.symm s k)) = 0
    rw [Module.Basis.coord_apply,Module.Basis.repr_self]
    apply Finsupp.single_eq_of_ne
    intro e
    apply hit
    apply (mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp
    exact ⟨j,e⟩

theorem nativeBasisTuple_ext (n : ℕ) {f g : E [⋀^Fin n]→L[ℝ] ℝ}
    (h : ∀ s : exteriorIndices E n, f (nativeBasisTuple n s) = g (nativeBasisTuple n s)) : f = g := by
  classical
  have he : f.toAlternatingMap = g.toAlternatingMap := by
    apply (Module.finBasis ℝ E).ext_alternating
    intro v hv
    let b : Fin n ↪ Fin (Module.finrank ℝ E) := ⟨v,hv⟩
    let s : exteriorIndices E n := ofFinEmb n (Fin (Module.finrank ℝ E)) b
    let e : Fin n ↪o Fin (Module.finrank ℝ E) := ofFinEmbEquiv.symm s
    have hvRange : Set.range v = Set.range e := by
      ext x
      rw [mem_range_ofFinEmbEquiv_symm_iff_mem]
      exact (mem_ofFinEmb_iff_mem_range n _ b x).symm
    have hp : ∀ i, ∃ j, e j = v i := fun i => by
      have hx : v i ∈ Set.range v := ⟨i,rfl⟩
      rw [hvRange] at hx
      exact hx
    choose p hp using hp
    have hpi : Function.Injective p := fun i j h' => hv (by rw [← hp i,← hp j,h'])
    let π := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpi)
    have hV : (fun i => (Module.finBasis ℝ E) (v i)) = nativeBasisTuple n s ∘ π := by
      funext i
      change modelFrame (v i) = modelFrame (e (p i))
      rw [hp]
    rw [hV,AlternatingMap.map_perm,AlternatingMap.map_perm]
    exact congrArg (fun a : ℝ => (Equiv.Perm.sign π) • a) (h s)
  exact ContinuousAlternatingMap.ext (fun u => congrArg (fun F : E [⋀^Fin n]→ₗ[ℝ] ℝ => F u) he)

def realizeAlternatingExterior (n : ℕ) (f : E [⋀^Fin n]→L[ℝ] ℝ) : EA (Module.Dual ℝ E) :=
  ∑ s : exteriorIndices E n, f (nativeBasisTuple n s) • nativeBasisWedge n s

theorem realizeAlternatingExterior_degree (n : ℕ) (f : E [⋀^Fin n]→L[ℝ] ℝ) :
    realizeAlternatingExterior n f ∈ ⋀[ℝ]^n (Module.Dual ℝ E) := by
  exact Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (nativeBasisWedge_degree n s))

theorem exteriorTupleContinuous_realize (n : ℕ) (f : E [⋀^Fin n]→L[ℝ] ℝ) :
    exteriorTupleContinuous n (realizeAlternatingExterior n f) = f := by
  classical
  apply nativeBasisTuple_ext n
  intro s
  rw [realizeAlternatingExterior,map_sum]
  simp only [map_smul,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    exteriorTupleContinuous_apply,exteriorTuple_nativeBasisWedge,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp [Finset.sum_ite_eq]

theorem realizeAlternatingExterior_evaluate (n : ℕ) {a : EA (Module.Dual ℝ E)}
    (ha : a ∈ ⋀[ℝ]^n (Module.Dual ℝ E)) :
    realizeAlternatingExterior n (exteriorTupleContinuous n a) = a :=
  exteriorTupleContinuous_inj n (realizeAlternatingExterior_degree _ _) ha
    (exteriorTupleContinuous_realize _ _)

theorem realizeAlternatingExterior_natural {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E →L[ℝ] F) (n : ℕ) (a : F [⋀^Fin n]→L[ℝ] ℝ) :
    realizeAlternatingExterior n (a.compContinuousLinearMap f) =
      ExteriorAlgebra.map f.toLinearMap.dualMap (realizeAlternatingExterior n a) := by
  apply exteriorTupleContinuous_inj n (realizeAlternatingExterior_degree _ _)
    (exteriorMap_homogeneous _ (realizeAlternatingExterior_degree _ _))
  rw [exteriorTupleContinuous_realize,exteriorTupleContinuous_natural,exteriorTupleContinuous_realize]

#print axioms fibreInsert_ιMulti_zero
#print axioms exteriorTuple_ιMulti_missing
#print axioms exteriorTuple_ιMulti_dual
#print axioms nativeBasisWedge_degree
#print axioms exteriorTuple_nativeBasisWedge
#print axioms nativeBasisTuple_ext
#print axioms realizeAlternatingExterior_degree
#print axioms exteriorTupleContinuous_realize
#print axioms realizeAlternatingExterior_evaluate
#print axioms realizeAlternatingExterior_natural

end CannasHarness.HW23
