-- Changes the marks that epub.py left back into code and figures.
function CodeBlock(block)
  local name = block.text:match("^%%%%html (%S+)$")
  if name then
    local file = assert(io.open(name, "r"))
    local text = file:read("a")
    file:close()
    return pandoc.RawBlock("html", text)
  end
  local picture, alt = block.text:match("^%%%%figure (%S+) (.+)$")
  if picture then
    return pandoc.Div(pandoc.Plain(pandoc.Image(alt, picture)), { class = "figure" })
  end
end

-- Gives the words Proved, Tested and Assumed at the end of a chapter each its colour.
function DefinitionList(list)
  for _, item in ipairs(list.content) do
    local word = pandoc.utils.stringify(item[1])
    if word == "Proved" or word == "Tested" or word == "Assumed" then
      item[1] = pandoc.Inlines(pandoc.Span(item[1], { class = word:lower() }))
    end
  end
  return list
end
