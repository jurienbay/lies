-- Define the object-level syntax, that is to say deep embedding
inductive Form where
  | bot : Form
  | atom : String → Form
  | imp : Form → Form → Form

infixr:60 " ⟹ " => Form.imp

-- Then define the symbol machines derivation rules (i.e., an unsound proof system)
inductive FakeProof : List Form → Form → Type where
  | ax {Γ φ} : φ ∈ Γ → FakeProof Γ φ
  | impIntro {Γ φ ψ} : FakeProof (φ :: Γ) ψ → FakeProof Γ (φ ⟹ ψ)
  | impElim {Γ φ ψ} : FakeProof Γ (φ ⟹ ψ) → FakeProof Γ φ → FakeProof Γ ψ
  -- The "fake proof" generator rule: assert any formula for free
  | bluff {Γ} (φ : Form) (reason : String) : FakeProof Γ φ

notation:50 Γ " ⊢ᶠ " φ => FakeProof Γ φ

def Form.toString : Form → String
  | .bot => "⊥"
  | .atom s => s
  | .imp φ ψ => s!"({φ.toString} ⟹ {ψ.toString})"

def FakeProof.render : {Γ : List Form} → {φ : Form} → FakeProof Γ φ → String
  | _, φ, .ax _ => s!"[ax] ⊢ {φ.toString}"
  | _, φ ⟹ ψ, .impIntro d => s!"[⟹I] ⊢ {(φ ⟹ ψ).toString}\n  └─ {d.render}"
  | _, ψ, .impElim d₁ d₂ => s!"[⟹E] ⊢ {ψ.toString}\n  ├─ {d₁.render}\n  └─ {d₂.render}"
  | _, φ, .bluff _ reason => s!"[BLUFF: \"{reason}\"] ⊢ {φ.toString}"

-- A genuine Lean proof that our machine generates a fake proof of ⊥
theorem machine_proves_bot : Nonempty ([] ⊢ᶠ Form.bot) :=
  ⟨FakeProof.bluff Form.bot "proof left as an exercise to the reader"⟩

-- A concrete fake proof of (P ⟹ Q) when P and Q are unrelated atoms
def fakeImplProof : [] ⊢ᶠ (Form.atom "P" ⟹ Form.atom "Q") :=
  FakeProof.impIntro (FakeProof.bluff (Form.atom "Q") "obvious by inspection")

-- Also prove some meta-theorems about the machine's behavior,
-- such as proving that *every* formula in the language is "provable"
theorem everything_is_provable (φ : Form) : Nonempty ([] ⊢ᶠ φ) :=
  ⟨FakeProof.bluff φ "trivial"⟩

#eval IO.println (fakeImplProof.render)
#print axioms machine_proves_bot
#print axioms everything_is_provable
