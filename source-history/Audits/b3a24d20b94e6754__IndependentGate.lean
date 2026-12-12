import CannasHarness.Chapter05ThirdIterateComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasThirdIterationRaw
open CannasHarness.Smooth
open Ch05TripleCriticalDictionary Ch05ThirdIterateDifferential Ch05ThirdIterateComplete
open Ch05FixedPointCriticalComplete
section General
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance generatingProductCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance

theorem raw_book_exercise (f:M×M→ℝ) (φ:CotangentBundle E M→CotangentBundle E M)
    (hg:GeneratesCotangentMap (E:=E) f φ)
    (W:M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E×E)
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,E×E) IR (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) :
    GeneratesCotangentMap (E:=E) (fun xy:M×M => f (xy.1,(W xy).1)+f ((W xy).1,(W xy).2)+f ((W xy).2,xy.2)) (φ^[3]) :=
  third_iterate_book_exercise f φ hg W hW

theorem raw_selector_smooth (f:M×M→ℝ) (hf:ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (W:M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E×E)
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,E×E) IR (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) :
    ContMDiff 𝓘(ℝ,E×E) 𝓘(ℝ,E×E) ∞ W := triple_selector_smooth f hf W hW

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem raw_pair_stationarity (f:M×M→ℝ) (hf:ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (x y z u:M) (hc:mfderiv 𝓘(ℝ,E×E) IR (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (z,u)=0) :
    (show E→L[ℝ]ℝ from partialY (E:=E) f x z)+(show E→L[ℝ]ℝ from partialX (E:=E) f z u)=0 ∧
    (show E→L[ℝ]ℝ from partialY (E:=E) f z u)+(show E→L[ℝ]ℝ from partialX (E:=E) f u y)=0 :=
  (triple_middle_critical_iff f hf x y z u).1 hc

theorem raw_action_smooth (f:M×M→ℝ) (hf:ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (W:M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E×E)
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,E×E) IR (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) :
    ContMDiff 𝓘(ℝ,E×E) IR ∞ (fun xy:M×M => f (xy.1,(W xy).1)+f ((W xy).1,(W xy).2)+f ((W xy).2,xy.2)) := by
  obtain ⟨hz,hu⟩:=selector_components_smooth W (triple_selector_smooth f hf W hW)
  exact triple_action_smooth f hf _ _ hz hu

theorem raw_partialX (f:M×M→ℝ) (hf:ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (W:M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E×E)
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,E×E) IR (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) (x y:M) :
    partialX (E:=E) (fun xy:M×M => f (xy.1,(W xy).1)+f ((W xy).1,(W xy).2)+f ((W xy).2,xy.2)) x y=partialX (E:=E) f x (W (x,y)).1 := by
  obtain ⟨hz,hu⟩:=selector_components_smooth W (triple_selector_smooth f hf W hW)
  apply triple_action_partialX f hf _ _ hz hu _ x y
  intro a b
  exact (triple_middle_critical_iff f hf a b _ _).1 (hW a b).1.1

theorem raw_partialY (f:M×M→ℝ) (hf:ContMDiff 𝓘(ℝ,E×E) IR ∞ f)
    (W:M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E×E)
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,E×E) IR (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) (x y:M) :
    partialY (E:=E) (fun xy:M×M => f (xy.1,(W xy).1)+f ((W xy).1,(W xy).2)+f ((W xy).2,xy.2)) x y=partialY (E:=E) f (W (x,y)).2 y := by
  obtain ⟨hz,hu⟩:=selector_components_smooth W (triple_selector_smooth f hf W hW)
  apply triple_action_partialY f hf _ _ hz hu _ x y
  intro a b
  exact (triple_middle_critical_iff f hf a b _ _).1 (hW a b).1.1

theorem raw_actual_graph (f:M×M→ℝ) (φ:CotangentBundle E M→CotangentBundle E M)
    (hg:GeneratesCotangentMap (E:=E) f φ)
    (W:M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E×E)
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,E×E) IR (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) (p q:CotangentBundle E M) :
    φ (φ (φ p))=q ↔ p.snd=partialX (E:=E) (fun xy:M×M => f (xy.1,(W xy).1)+f ((W xy).1,(W xy).2)+f ((W xy).2,xy.2)) p.proj q.proj ∧
      q.snd= -partialY (E:=E) (fun xy:M×M => f (xy.1,(W xy).1)+f ((W xy).1,(W xy).2)+f ((W xy).2,xy.2)) p.proj q.proj :=
  (third_iterate_book_exercise f φ hg W hW).2 p q

theorem raw_book_equation (f:M×M→ℝ) (φ:CotangentBundle E M→CotangentBundle E M)
    (hg:GeneratesCotangentMap (E:=E) f φ)
    (W:M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E×E)
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,E×E) IR (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) (x y:M) :
    (φ^[3]) (⟨x,partialX (E:=E) (fun xy:M×M => f (xy.1,(W xy).1)+f ((W xy).1,(W xy).2)+f ((W xy).2,xy.2)) x y⟩ : CotangentBundle E M)=
      ⟨y,-partialY (E:=E) (fun xy:M×M => f (xy.1,(W xy).1)+f ((W xy).1,(W xy).2)+f ((W xy).2,xy.2)) x y⟩ :=
  ((third_iterate_book_exercise f φ hg W hW).2 _ _).2 ⟨rfl,rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem raw_product_critical (g:M×M→ℝ) (hg:ContMDiff 𝓘(ℝ,E×E) IR ∞ g) (x y:M) :
    mfderiv 𝓘(ℝ,E×E) IR g (x,y)=0 ↔ partialX (E:=E) g x y=0 ∧ partialY (E:=E) g x y=0 :=
  critical_pair_iff g hg x y

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem raw_general_positive_iterate (φ:CotangentBundle E M→CotangentBundle E M)
    (n:ℕ) (hn:0<n) (F:M×M→ℝ) (hF:GeneratesCotangentMap (E:=E) F (φ^[n])) :
    ∃ e:{p:CotangentBundle E M // (φ^[n]) p=p}≃
      {x:M // mfderiv IE IR (fun t:M => F (t,t)) x=0},∀ p,(e p).1=p.1.proj :=
  positive_iterate_fixed_critical φ n hn F hF

theorem raw_empty [IsEmpty M] (f:M×M→ℝ) (φ:CotangentBundle E M→CotangentBundle E M)
    (hg:GeneratesCotangentMap (E:=E) f φ)
    (W:M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E×E)
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,E×E) IR (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) :
    GeneratesCotangentMap (E:=E) (fun xy:M×M => f (xy.1,(W xy).1)+f ((W xy).1,(W xy).2)+f ((W xy).2,xy.2)) (φ^[3]) :=
  third_iterate_book_exercise f φ hg W hW

theorem raw_periodic_critical (f:M×M→ℝ) (φ:CotangentBundle E M→CotangentBundle E M)
    (hg:GeneratesCotangentMap (E:=E) f φ)
    (W:M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E×E)
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,E×E) IR (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) :
    ∃ e:{p:CotangentBundle E M // (φ^[3]) p=p}≃
      {x:M // mfderiv IE IR (fun t:M => f (t,(W (t,t)).1)+f ((W (t,t)).1,(W (t,t)).2)+f ((W (t,t)).2,t)) x=0},
      ∀ p,(e p).1=p.1.proj :=
  positive_iterate_fixed_critical φ 3 (by decide) _ (third_iterate_book_exercise f φ hg W hW)
end General

section ZeroDimension
variable {M:Type*} [TopologicalSpace M] [ChartedSpace (Fin 0→ℝ) M]
  [IsManifold 𝓘(ℝ,Fin 0→ℝ) ∞ M]
local instance zeroProductCharts : ChartedSpace ((Fin 0→ℝ)×(Fin 0→ℝ)) (M×M) := by
  change ChartedSpace (ModelProd (Fin 0→ℝ) (Fin 0→ℝ)) (M×M)
  infer_instance
theorem raw_zero_dimension (f:M×M→ℝ)
    (φ:CotangentBundle (Fin 0→ℝ) M→CotangentBundle (Fin 0→ℝ) M)
    (hg:GeneratesCotangentMap (E:=Fin 0→ℝ) f φ)
    (W:M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=(Fin 0→ℝ)×(Fin 0→ℝ))
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,(Fin 0→ℝ)×(Fin 0→ℝ)) 𝓘(ℝ,ℝ) (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) :
    GeneratesCotangentMap (E:=Fin 0→ℝ) (fun xy:M×M => f (xy.1,(W xy).1)+f ((W xy).1,(W xy).2)+f ((W xy).2,xy.2)) (φ^[3]) :=
  third_iterate_book_exercise f φ hg W hW

end ZeroDimension

#print axioms raw_book_exercise
#print axioms raw_selector_smooth
#print axioms raw_pair_stationarity
#print axioms raw_action_smooth
#print axioms raw_partialX
#print axioms raw_partialY
#print axioms raw_actual_graph
#print axioms raw_book_equation
#print axioms raw_product_critical
#print axioms raw_general_positive_iterate
#print axioms raw_empty
#print axioms raw_periodic_critical
#print axioms raw_zero_dimension
end CannasThirdIterationRaw
