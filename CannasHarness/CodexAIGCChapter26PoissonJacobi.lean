import CannasHarness.CodexAIGCChapter26PoissonMorphism

/-! Theorem 18.6, PDF117:b002, and §26.1 PDF172:b007:
the Poisson Jacobi identity from the actual closed symplectic form. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch26HamiltonianExact
open Set Filter VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem ext_two
    (a : E → E [⋀^Fin 2]→L[ℝ] ℝ) {x : E}
    (ha : DifferentiableAt ℝ a x) (u v w : E) :
    extDeriv a x ![u,v,w] =
      fderiv ℝ a x u ![v,w] - fderiv ℝ a x v ![u,w] +
        fderiv ℝ a x w ![u,v] := by
  rw [extDeriv_apply ha, Fin.sum_univ_three]
  have h1 : (1 : Fin 3).removeNth ![u,v,w] = ![u,w] := by ext k; fin_cases k <;> rfl
  have h2 : (2 : Fin 3).removeNth ![u,v,w] = ![u,v] := by ext k; fin_cases k <;> rfl
  simp [h1,h2,fderiv_continuousAlternatingMap_apply_const_apply ha]
  ring

private theorem pair_skew (a : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    a ![v,u] = - a ![u,v] := by
  have h := a.toAlternatingMap.map_swap (v := ![u,v]) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have he : ![u,v] ∘ (Equiv.swap (0 : Fin 2) 1) = ![v,u] := by
    ext i; fin_cases i <;> simp
  rw [he] at h
  exact h

private theorem pair_derivative
    (a : E → E [⋀^Fin 2]→L[ℝ] ℝ) (X Y : E → E) {x : E}
    (ha : DifferentiableAt ℝ a x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (v : E) :
    fderiv ℝ (fun y => a y ![X y,Y y]) x v =
      fderiv ℝ a x v ![X x,Y x] +
      a x ![fderiv ℝ X x v,Y x] + a x ![X x,fderiv ℝ Y x v] := by
  let g : Fin 2 → E → E := ![X,Y]
  have hg : ∀ i, DifferentiableAt ℝ (g i) x := by
    intro i; fin_cases i
    · exact hX
    · exact hY
  have h := fderiv_continuousAlternatingMap_apply_apply ha hg v
  rw [Fin.sum_univ_two] at h
  have h0 : Function.update (g · x) (0 : Fin 2) (fderiv ℝ (g 0) x v) =
      ![fderiv ℝ X x v,Y x] := by
    ext i; fin_cases i <;> simp [g, Function.update]
  have h1 : Function.update (g · x) (1 : Fin 2) (fderiv ℝ (g 1) x v) =
      ![X x,fderiv ℝ Y x v] := by
    ext i; fin_cases i <;> simp [g, Function.update]
  rw [h0,h1] at h
  have he (y : E) : (g · y) = ![X y,Y y] := by ext i; fin_cases i <;> rfl
  simpa only [he, ← add_assoc] using h


private theorem first_sub (a : E [⋀^Fin 2]→L[ℝ] ℝ) (b c v : E) :
    a ![b-c,v] = a ![b,v] - a ![c,v] := by
  have hup (d : E) : Function.update ![(0:E),v] (0 : Fin 2) d = ![d,v] := by
    ext i; fin_cases i <;> simp [Function.update]
  have h := map_sub (a.toContinuousLinearMap ![0,v] (0 : Fin 2)) b c
  change a (Function.update ![0,v] 0 (b-c)) =
    a (Function.update ![0,v] 0 b) - a (Function.update ![0,v] 0 c) at h
  simpa only [hup] using h

/-- The cyclic exterior derivative identity on a Euclidean chart, with
variable fields and the ordinary Lie bracket. -/
theorem ch26_chart_cyclic_dω
    (a : E → E [⋀^Fin 2]→L[ℝ] ℝ) (X Y Z : E → E) {x : E}
    (ha : DifferentiableAt ℝ a x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    extDeriv a x ![X x,Y x,Z x] =
      (fderiv ℝ (fun y => a y ![Y y,Z y]) x (X x) +
        fderiv ℝ (fun y => a y ![Z y,X y]) x (Y x) +
        fderiv ℝ (fun y => a y ![X y,Y y]) x (Z x)) -
      (a x ![lieBracket ℝ X Y x,Z x] + a x ![lieBracket ℝ Y Z x,X x] +
        a x ![lieBracket ℝ Z X x,Y x]) := by
  rw [ext_two a ha, pair_derivative a Y Z ha hY hZ,
    pair_derivative a Z X ha hZ hX, pair_derivative a X Y ha hX hY]
  simp only [lieBracket, first_sub]
  rw [pair_skew (fderiv ℝ a x (Y x)) (X x) (Z x),
    pair_skew (a x) (fderiv ℝ Z x (X x)) (Y x),
    pair_skew (a x) (fderiv ℝ X x (Y x)) (Z x),
    pair_skew (a x) (fderiv ℝ Y x (Z x)) (X x)]
  ring


variable {M : Type*} [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [FiniteDimensional ℝ E] in
private theorem center_inverse_chart (p : M) :
    (mfderiv IE IE (chartAt E p).symm (chartAt E p p) : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
  have hr : range IE = (univ : Set E) := by simp
  have h := mfderivWithin_range_extChartAt_symm (I := IE) (x := p)
  rw [hr,mfderivWithin_univ, extChartAt_coe_symm] at h
  exact h

omit [FiniteDimensional ℝ E] in
private theorem center_chart_field (X : SmoothVectorField E M) (p : M) :
    ch26ChartField X p (chartAt E p p) = X.atPoint p := by
  let e := chartAt E p
  let L : M → E →L[ℝ] E := fun q => mfderiv IE IE e q
  let U : M → E := X.atPoint
  change L (e.symm (e p)) (U (e.symm (e p))) = U p
  rw [e.left_inv (mem_chart_source E p)]
  have h := mfderiv_extChartAt_self (I := IE) (x := p)
  have he : (⇑(extChartAt IE p) : M → E) = e := rfl
  rw [he] at h
  exact DFunLike.congr_fun (show L p = ContinuousLinearMap.id ℝ E from h) (U p)

private theorem center_chart_form (w : SymplecticForm E M) (p : M) (u v : E) :
    Form.inChart w.form p (chartAt E p p) ![u,v] = w.form.eval₂ p u v := by
  let e := chartAt E p
  let L : E →L[ℝ] E := mfderiv IE IE e.symm (e p)
  let W : M → E [⋀^Fin 2]→L[ℝ] ℝ := fun q => w.form q
  change ((W (e.symm (e p))).compContinuousLinearMap L) ![u,v] = W p ![u,v]
  rw [e.left_inv (mem_chart_source E p),show L = ContinuousLinearMap.id ℝ E from center_inverse_chart p]
  rfl

private theorem chart_pair_agrees (w : SymplecticForm E M) (X Y : SmoothVectorField E M)
    (p : M) {z : E} (hz : z ∈ (chartAt E p).target) :
    Form.inChart w.form p z ![ch26ChartField X p z,ch26ChartField Y p z] =
      w.form.eval₂ ((chartAt E p).symm z) (X.atPoint ((chartAt E p).symm z))
        (Y.atPoint ((chartAt E p).symm z)) := by
  let e := chartAt E p
  let q := e.symm z
  let D : E →L[ℝ] E := mfderiv IE IE e q
  let S : E →L[ℝ] E := mfderiv IE IE e.symm z
  have h0 := (mdifferentiable_chart (I := IE) p).symm_comp_deriv (e.map_target hz)
  let Sf : E → E →L[ℝ] E := fun x => mfderiv IE IE e.symm x
  have h1 : Sf (e q) = S := congrArg Sf (e.right_inv hz)
  have hSD : S.comp D = ContinuousLinearMap.id ℝ E :=
    (congrArg (fun L : E →L[ℝ] E => L.comp D) h1).symm.trans h0
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form q
  let a : E := X.atPoint q
  let b : E := Y.atPoint q
  change W (fun i => S (![(D a),(D b)] i)) = W ![a,b]
  congr 1
  funext i
  fin_cases i
  · exact DFunLike.congr_fun hSD a
  · exact DFunLike.congr_fun hSD b

/-- With the existing convention, the Poisson value is the first
Hamiltonian's differential on the second Hamiltonian's generator. -/
theorem ch26PoissonBracket_eq_differential
    (w : SymplecticForm E M) (F : SmoothHamiltonians E M) (G : M → ℝ) (p : M) :
    poissonBracket w F.1 G p = mfderiv IE IR F.1 p (hamiltonianVector w G p) := by
  unfold poissonBracket
  rw [← ch26SmoothHamiltonianField_eq w F]
  exact (ch26SmoothHamiltonianField_generates w F).2 p _

private theorem chart_poisson_derivative
    (w : SymplecticForm E M) (F G : SmoothHamiltonians E M) (p : M) :
    fderiv ℝ (fun z => Form.inChart w.form p z ![
        ch26ChartField (ch26SmoothHamiltonianField w F) p z,
        ch26ChartField (ch26SmoothHamiltonianField w G) p z]) (chartAt E p p) =
      (mfderiv IE IR (poissonBracket w F.1 G.1) p : E →L[ℝ] ℝ) := by
  let e := chartAt E p
  let y := e p
  let H := poissonBracket w F.1 G.1
  have hp : p ∈ e.source := mem_chart_source E p
  have ht : y ∈ e.target := e.map_source hp
  have heq : (fun z => Form.inChart w.form p z ![
        ch26ChartField (ch26SmoothHamiltonianField w F) p z,
        ch26ChartField (ch26SmoothHamiltonianField w G) p z]) =ᶠ[𝓝 y] H ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    rw [chart_pair_agrees w _ _ p hz, ch26SmoothHamiltonianField_eq, ch26SmoothHamiltonianField_eq]
    rfl
  rw [heq.fderiv_eq]
  have hH : MDifferentiableAt IE IR H p :=
    (ch26PoissonBracket_smooth w F G).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt IE IE e.symm y :=
    (mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm ht
  have hH' : MDifferentiableAt IE IR H (e.symm y) := by
    have hx : e.symm y = p := e.left_inv hp
    rwa [hx]
  have hd := mfderiv_comp y hH' hs
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ (H ∘ e.symm) y =
    (show E →L[ℝ] ℝ from mfderiv IE IR H (e.symm y)).comp
      (show E →L[ℝ] E from mfderiv IE IE e.symm y) at hd
  rw [show (mfderiv IE IE e.symm y : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E from center_inverse_chart p,
    ContinuousLinearMap.comp_id] at hd
  have hχ : e.symm y = p := e.left_inv hp
  exact hd.trans (congrArg (fun q => (show E →L[ℝ] ℝ from mfderiv IE IR H q)) hχ)

private theorem poisson_skew (w : SymplecticForm E M) (F G : M → ℝ) (p : M) :
    poissonBracket w F G p = -poissonBracket w G F p := by
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
  exact pair_skew W (hamiltonianVector w G p) (hamiltonianVector w F p)

/-- The full scalar Jacobi identity, not merely its image modulo constants. -/
theorem ch26PoissonJacobi (w : SymplecticForm E M) : poissonJacobiStatement w := by
  intro f g h hf hg hh p
  let F : SmoothHamiltonians E M := ⟨f,hf⟩
  let G : SmoothHamiltonians E M := ⟨g,hg⟩
  let H : SmoothHamiltonians E M := ⟨h,hh⟩
  let X := ch26SmoothHamiltonianField w F
  let Y := ch26SmoothHamiltonianField w G
  let Z := ch26SmoothHamiltonianField w H
  let y := chartAt E p p
  let a := Form.inChart w.form p
  have ht := (chartAt E p).map_source (mem_chart_source E p)
  have hn := (chartAt E p).open_target.mem_nhds ht
  have hw : extDeriv a y = 0 := by
    have h0 := w.isSymplectic.2.1 p y ht
    unfold extDerivWithin at h0
    rwa [fderivWithin_of_mem_nhds hn] at h0
  have hd := ch26_chart_cyclic_dω a (ch26ChartField X p) (ch26ChartField Y p) (ch26ChartField Z p)
    (((w.isSymplectic.1 p y ht).contDiffAt hn).differentiableAt (by simp))
    (((smoothVectorField_coordInChart X p y ht).contDiffAt hn).differentiableAt (by simp))
    (((smoothVectorField_coordInChart Y p y ht).contDiffAt hn).differentiableAt (by simp))
    (((smoothVectorField_coordInChart Z p y ht).contDiffAt hn).differentiableAt (by simp))
  rw [hw, ← ch26_native_bracket_eq_chart_center X Y p, ← ch26_native_bracket_eq_chart_center Y Z p,
    ← ch26_native_bracket_eq_chart_center Z X p,
    chart_poisson_derivative w G H p, chart_poisson_derivative w H F p,
    chart_poisson_derivative w F G p, center_chart_field X p, center_chart_field Y p,
    center_chart_field Z p] at hd
  change (0 : ℝ) = _ at hd
  let df : (M → ℝ) → E →L[ℝ] ℝ := fun K => mfderiv IE IR K p
  change (0 : ℝ) =
      (df (poissonBracket w g h) (X.atPoint p) +
       df (poissonBracket w h f) (Y.atPoint p) +
       df (poissonBracket w f g) (Z.atPoint p)) -
      (Form.inChart w.form p y ![mlieBracket IE X.atPoint Y.atPoint p,Z.atPoint p] +
       Form.inChart w.form p y ![mlieBracket IE Y.atPoint Z.atPoint p,X.atPoint p] +
       Form.inChart w.form p y ![mlieBracket IE Z.atPoint X.atPoint p,Y.atPoint p]) at hd
  rw [center_chart_form,center_chart_form,center_chart_form] at hd
  have hX := ch26SmoothHamiltonianField_eq w F
  have hY := ch26SmoothHamiltonianField_eq w G
  have hZ := ch26SmoothHamiltonianField_eq w H
  change X.atPoint = _ at hX
  change Y.atPoint = _ at hY
  change Z.atPoint = _ at hZ
  rw [hX,hY,hZ] at hd
  let FG : SmoothHamiltonians E M := ⟨poissonBracket w f g,ch26PoissonBracket_smooth w F G⟩
  let GH : SmoothHamiltonians E M := ⟨poissonBracket w g h,ch26PoissonBracket_smooth w G H⟩
  let HF : SmoothHamiltonians E M := ⟨poissonBracket w h f,ch26PoissonBracket_smooth w H F⟩
  have hpair (A B C : SmoothHamiltonians E M) :
      w.form.eval₂ p (mlieBracket IE (hamiltonianVector w A.1) (hamiltonianVector w B.1) p)
        (hamiltonianVector w C.1 p) = -poissonBracket w (poissonBracket w A.1 B.1) C.1 p := by
    let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
    let u : E := hamiltonianVector w (poissonBracket w A.1 B.1) p
    let v : E := hamiltonianVector w C.1 p
    have he := ch26HamiltonianVector_poisson_eq_neg_bracket w A B p
    have he' : (mlieBracket IE (hamiltonianVector w A.1) (hamiltonianVector w B.1) p : E) = -u := by
      change u = -_ at he
      rw [he, neg_neg]
    change W ![(mlieBracket IE (hamiltonianVector w A.1) (hamiltonianVector w B.1) p : E),v] = -W ![u,v]
    rw [he']
    have hsub := first_sub W 0 u v
    rw [zero_sub, W.map_coord_zero (0 : Fin 2) (show (![0,v] : Fin 2 → E) 0 = 0 from rfl),
      zero_sub] at hsub
    exact hsub
  have hdf (A B : SmoothHamiltonians E M) : df A.1 (hamiltonianVector w B.1 p) =
      poissonBracket w A.1 B.1 p :=
    (ch26PoissonBracket_eq_differential w A B.1 p).symm
  rw [hpair F G H,hpair G H F,hpair H F G, hdf GH F, hdf HF G, hdf FG H] at hd
  have h₁ := poisson_skew w f (poissonBracket w g h) p
  have h₂ := poisson_skew w g (poissonBracket w h f) p
  have h₃ := poisson_skew w h (poissonBracket w f g) p
  change poissonBracket w f (poissonBracket w g h) p +
    poissonBracket w g (poissonBracket w h f) p + poissonBracket w h (poissonBracket w f g) p = 0
  dsimp only [F,G,H,FG,GH,HF] at hd
  linarith

#print axioms ch26_chart_cyclic_dω
#print axioms ch26PoissonBracket_eq_differential
#print axioms ch26PoissonJacobi
end CannasHarness.Smooth.Ch26HamiltonianExact
