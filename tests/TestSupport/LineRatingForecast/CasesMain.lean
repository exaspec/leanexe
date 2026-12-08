module

public import TestSupport.Modules.LineRatingForecast

@[expose] public section

/-! The cases of the module `lineratingforecast`, which `make case-lines` collects. -/

def main : IO Unit := Demos.LineRatingForecast.Cases.lines
